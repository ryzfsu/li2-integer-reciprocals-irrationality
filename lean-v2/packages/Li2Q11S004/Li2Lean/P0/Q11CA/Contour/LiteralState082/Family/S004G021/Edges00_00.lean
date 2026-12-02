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
def q11EdgeS004G021082P00U : Rat := ((2616912503804904051039 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082P00LogArgument : Rat := ((8135464588292286873032114012612993116979521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082P00AtanArgument : Rat := ((2616912503804904051039 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082P00U_exact : q11EdgeS004G021082X - pinnedEdge 0 = q11EdgeS004G021082P00U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (8 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (2616912503804904051039 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 0) = N3.frac (2616912503804904051039) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P00U = N3.frac (2616912503804904051039) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2616912503804904051039 : Int) * 1446370555210134805000 = (2616912503804904051039 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 0) = q11EdgeS004G021082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P00LogArgument_exact : q11EdgeS004G021082P00U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P00LogArgument := by
  have hBridge1 : q11EdgeS004G021082P00U = N3.frac (2616912503804904051039) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2616912503804904051039 : Int) * (2616912503804904051039 : Int) * (2091987782978873614109490186272388025000000 : Int) = (6848231052570451959406489012612993116979521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082P00U * q11EdgeS004G021082P00U) = N3.frac (6848231052570451959406489012612993116979521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00U ^ 2) = (q11EdgeS004G021082P00U * q11EdgeS004G021082P00U) := pow_two q11EdgeS004G021082P00U
  have hBridge8 : (q11EdgeS004G021082P00U ^ 2) = N3.frac (6848231052570451959406489012612993116979521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6848231052570451959406489012612993116979521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (8135464588292286873032114012612993116979521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P00U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (8135464588292286873032114012612993116979521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P00LogArgument = N3.frac (8135464588292286873032114012612993116979521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8135464588292286873032114012612993116979521 : Int) * 2091987782978873614109490186272388025000000 = (8135464588292286873032114012612993116979521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082P00U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P00AtanArgument_exact : q11EdgeS004G021082P00U / q11EdgeS004G021082Y = q11EdgeS004G021082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P00U = N3.frac (2616912503804904051039) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2616912503804904051039 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (2616912503804904051039 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P00U / q11EdgeS004G021082Y) = N3.frac (2616912503804904051039) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P00AtanArgument = N3.frac (2616912503804904051039) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2616912503804904051039 : Int) * 1134563147525000000000 = (2616912503804904051039 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P00U / q11EdgeS004G021082Y) = q11EdgeS004G021082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P00LogK : Int := 2
def q11EdgeS004G021082P00LogDown : Rat := ((1068963928107 : Rat) / 1099511627776)
def q11EdgeS004G021082P00LogUp : Rat := ((267240982027 : Rat) / 274877906944)
def q11EdgeS004G021082P00LogY : Rat := ((-30547699669 : Rat) / 2168475555883)
theorem q11EdgeS004G021082P00LogK_exact : logRed q11EdgeS004G021082P00LogArgument = q11EdgeS004G021082P00LogK := by
  have hBridge1 : q11EdgeS004G021082P00LogArgument = N3.frac (8135464588292286873032114012612993116979521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (966503208330429657149569326182339842002881 : Int) * 8135464588292286873032114012612993116979521 + (-3758603510889862107423307852033375909918468 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P00LogArgument.num = (8135464588292286873032114012612993116979521 : Int) ∧ q11EdgeS004G021082P00LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (966503208330429657149569326182339842002881) (-3758603510889862107423307852033375909918468) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8135464588292286873032114012612993116979521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8135464588292286873032114012612993116979521 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8135464588292286873032114012612993116979521 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (8135464588292286873032114012612993116979521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (8135464588292286873032114012612993116979521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P00LogArgument / pow2z (2 : Int)) = N3.frac (8135464588292286873032114012612993116979521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (8135464588292286873032114012612993116979521 : Int) * 3 ≤ (4 : Int) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9065410762785117206655500942519229049061437 rfl
  have hBridge42 : (q11EdgeS004G021082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8367951131915494456437960745089552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8367951131915494456437960745089552099999999 rfl
  have hInt45 : (2 : Int) * 8367951131915494456437960745089552100000000 ≤ (8135464588292286873032114012612993116979521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7670491501045871706220420547659875150938563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8135464588292286873032114012612993116979521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G021082P00LogDown_exact : rdn (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK) = q11EdgeS004G021082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogArgument = N3.frac (8135464588292286873032114012612993116979521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8367951131915494456437960745089552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8135464588292286873032114012612993116979521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (8135464588292286873032114012612993116979521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK) = N3.frac (8135464588292286873032114012612993116979521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8367951131915494456437960745089552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1068963928107 : Int) * 8367951131915494456437960745089552100000000 ≤ (8135464588292286873032114012612993116979521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7454122501991401510934932876406244466775296 rfl
  have hInt18 : (8135464588292286873032114012612993116979521 : Int) * 1099511627776 < ((1068963928107 : Int)+1) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913828629924092945503027868683307633224703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK)) = N3.frac (1068963928107) 1099511627776 := root129_rdn_cert (1068963928107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P00LogDown = N3.frac (1068963928107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1068963928107 : Int) * 1099511627776 = (1068963928107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK)) = q11EdgeS004G021082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P00LogUp_exact : rup (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK) = q11EdgeS004G021082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogArgument = N3.frac (8135464588292286873032114012612993116979521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8367951131915494456437960745089552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8135464588292286873032114012612993116979521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (8135464588292286873032114012612993116979521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK) = N3.frac (8135464588292286873032114012612993116979521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8367951131915494456437960745089552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1068963928108 : Int)-1) * 8367951131915494456437960745089552100000000 < (8135464588292286873032114012612993116979521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7454122501991401510934932876406244466775295 rfl
  have hInt18 : (8135464588292286873032114012612993116979521 : Int) * 1099511627776 ≤ (1068963928108 : Int) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 913828629924092945503027868683307633224704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK)) = N3.frac (1068963928108) 1099511627776 := root129_rup_cert (1068963928108 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P00LogUp = N3.frac (267240982027) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1068963928108 : Int) * 274877906944 = (267240982027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P00LogArgument / pow2z q11EdgeS004G021082P00LogK)) = q11EdgeS004G021082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P00LogY_exact : logCoordinate q11EdgeS004G021082P00LogDown = q11EdgeS004G021082P00LogY := by
  have hBridge1 : q11EdgeS004G021082P00LogDown = N3.frac (1068963928107) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1068963928107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-30547699669 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P00LogDown - (1 : Rat)) = N3.frac (-30547699669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1068963928107 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2168475555883 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P00LogDown + (1 : Rat)) = N3.frac (2168475555883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-30547699669 : Int) * 1099511627776 * (2168475555883 : Int) = (-30547699669 : Int) * 1099511627776 * (2168475555883 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P00LogDown - (1 : Rat)) / (q11EdgeS004G021082P00LogDown + (1 : Rat))) = N3.frac (-30547699669) (2168475555883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P00LogDown = ((q11EdgeS004G021082P00LogDown - (1 : Rat)) / (q11EdgeS004G021082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P00LogDown = N3.frac (-30547699669) (2168475555883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt23 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-30547699669 : Int) * 2168475555883 = (-30547699669 : Int) * 2168475555883 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P00LogDown = q11EdgeS004G021082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P00LogH0 : Rat := ((1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396 : Rat) / 1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255)
def q11EdgeS004G021082P00LogH1 : Rat := ((80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781 : Rat) / 242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295)
def q11EdgeS004G021082P00LogH2 : Rat := ((10294942993529615638030417165326920062491177821837905589966643301109878058656 : Rat) / 51467418387623834079402012843715599163357536742622373797982003894086208635655)
def q11EdgeS004G021082P00LogH3 : Rat := ((312768002793980990995894919317809934338412280458505 : Rat) / 2189038089112455994023831959545586788588046683595379)
def q11EdgeS004G021082P00LogH4 : Rat := ((51733547058678551219392628 : Rat) / 465526337409746499735059211)
def q11EdgeS004G021082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P00LogP1 : Rat := ((933161955067422709561 : Rat) / 4702286236462085855909689)
def q11EdgeS004G021082P00LogP2 : Rat := ((870791234385254639935225725274546960812721 : Rat) / 22111495849620767616402343025712997864525724076721)
def q11EdgeS004G021082P00LogP3 : Rat := ((812589250734518547458998011132869509619468473954286336497125481 : Rat) / 103974582601260270867478813825688079117894013621459341006024250291083249769)
def q11EdgeS004G021082P00LogP4 : Rat := ((758277373882195482775262916352355893817082612743634336946061206586951760416835423841 : Rat) / 488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841)
def q11EdgeS004G021082P00LogP5 : Rat := ((707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801 : Rat) / 2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449)
def q11EdgeS004G021082P00LogP6 : Rat := ((660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361 : Rat) / 10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361)
theorem q11EdgeS004G021082P00LogH6_exact : hsum (q11EdgeS004G021082P00LogY ^ 2) 6 0 = q11EdgeS004G021082P00LogH6 := by
  have hBridge1 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt2 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge6 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge8 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P00LogH5_exact : hsum (q11EdgeS004G021082P00LogY ^ 2) 5 1 = q11EdgeS004G021082P00LogH5 := by
  have hBridge1 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt2 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge6 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge8 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933161955067422709561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4702286236462085855909689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH6)) = q11EdgeS004G021082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 5 0 q11EdgeS004G021082P00LogH6 q11EdgeS004G021082P00LogH5 q11EdgeS004G021082P00LogH6_exact hBridge32
theorem q11EdgeS004G021082P00LogH4_exact : hsum (q11EdgeS004G021082P00LogY ^ 2) 4 2 = q11EdgeS004G021082P00LogH4 := by
  have hBridge1 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt2 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge6 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge8 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogH4 = N3.frac (51733547058678551219392628) (465526337409746499735059211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51725148601082944415006579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933161955067422709561 : Int) * (1 : Int) * (51725148601082944415006579 : Int) = (933161955067422709561 : Int) * 4702286236462085855909689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH5) = N3.frac (933161955067422709561) (51725148601082944415006579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51725148601082944415006579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465526337409746499735059211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51725148601082944415006579 + (933161955067422709561 : Int) * 9) * (465526337409746499735059211 : Int) = (51733547058678551219392628 : Int) * 9 * 51725148601082944415006579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH5)) = N3.frac (51733547058678551219392628) (465526337409746499735059211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465526337409746499735059211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465526337409746499735059211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51733547058678551219392628 : Int) * 465526337409746499735059211 = (51733547058678551219392628 : Int) * 465526337409746499735059211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH5)) = q11EdgeS004G021082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 4 1 q11EdgeS004G021082P00LogH5 q11EdgeS004G021082P00LogH4 q11EdgeS004G021082P00LogH5_exact hBridge32
theorem q11EdgeS004G021082P00LogH3_exact : hsum (q11EdgeS004G021082P00LogY ^ 2) 3 3 = q11EdgeS004G021082P00LogH3 := by
  have hBridge1 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt2 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge6 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge8 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogH3 = N3.frac (312768002793980990995894919317809934338412280458505) (2189038089112455994023831959545586788588046683595379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P00LogH4 = N3.frac (51733547058678551219392628) (465526337409746499735059211) := rfl
  have hInt19 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (465526337409746499735059211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2189038089112455994023831959545586788588046683595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933161955067422709561 : Int) * (51733547058678551219392628 : Int) * (2189038089112455994023831959545586788588046683595379 : Int) = (48275777915848992490353668440393111548468516308 : Int) * 4702286236462085855909689 * 465526337409746499735059211 := rfl
  have hBridge23 : ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH4) = N3.frac (48275777915848992490353668440393111548468516308) (2189038089112455994023831959545586788588046683595379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2189038089112455994023831959545586788588046683595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2189038089112455994023831959545586788588046683595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2189038089112455994023831959545586788588046683595379 + (48275777915848992490353668440393111548468516308 : Int) * 7) * (2189038089112455994023831959545586788588046683595379 : Int) = (312768002793980990995894919317809934338412280458505 : Int) * 7 * 2189038089112455994023831959545586788588046683595379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH4)) = N3.frac (312768002793980990995894919317809934338412280458505) (2189038089112455994023831959545586788588046683595379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2189038089112455994023831959545586788588046683595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2189038089112455994023831959545586788588046683595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312768002793980990995894919317809934338412280458505 : Int) * 2189038089112455994023831959545586788588046683595379 = (312768002793980990995894919317809934338412280458505 : Int) * 2189038089112455994023831959545586788588046683595379 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH4)) = q11EdgeS004G021082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 3 2 q11EdgeS004G021082P00LogH4 q11EdgeS004G021082P00LogH3 q11EdgeS004G021082P00LogH4_exact hBridge32
theorem q11EdgeS004G021082P00LogH2_exact : hsum (q11EdgeS004G021082P00LogY ^ 2) 2 4 = q11EdgeS004G021082P00LogH2 := by
  have hBridge1 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt2 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge6 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge8 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogH2 = N3.frac (10294942993529615638030417165326920062491177821837905589966643301109878058656) (51467418387623834079402012843715599163357536742622373797982003894086208635655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P00LogH3 = N3.frac (312768002793980990995894919317809934338412280458505) (2189038089112455994023831959545586788588046683595379) := rfl
  have hInt19 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2189038089112455994023831959545586788588046683595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10293483677524766815880402568743119832671507348524474759596400778817241727131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933161955067422709561 : Int) * (312768002793980990995894919317809934338412280458505 : Int) * (10293483677524766815880402568743119832671507348524474759596400778817241727131 : Int) = (291863200969764430002919316760045963934094662686166074048504458527266305 : Int) * 4702286236462085855909689 * 2189038089112455994023831959545586788588046683595379 := rfl
  have hBridge23 : ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH3) = N3.frac (291863200969764430002919316760045963934094662686166074048504458527266305) (10293483677524766815880402568743119832671507348524474759596400778817241727131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10293483677524766815880402568743119832671507348524474759596400778817241727131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51467418387623834079402012843715599163357536742622373797982003894086208635655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10293483677524766815880402568743119832671507348524474759596400778817241727131 + (291863200969764430002919316760045963934094662686166074048504458527266305 : Int) * 5) * (51467418387623834079402012843715599163357536742622373797982003894086208635655 : Int) = (10294942993529615638030417165326920062491177821837905589966643301109878058656 : Int) * 5 * 10293483677524766815880402568743119832671507348524474759596400778817241727131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH3)) = N3.frac (10294942993529615638030417165326920062491177821837905589966643301109878058656) (51467418387623834079402012843715599163357536742622373797982003894086208635655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51467418387623834079402012843715599163357536742622373797982003894086208635655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51467418387623834079402012843715599163357536742622373797982003894086208635655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10294942993529615638030417165326920062491177821837905589966643301109878058656 : Int) * 51467418387623834079402012843715599163357536742622373797982003894086208635655 = (10294942993529615638030417165326920062491177821837905589966643301109878058656 : Int) * 51467418387623834079402012843715599163357536742622373797982003894086208635655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH3)) = q11EdgeS004G021082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 2 3 q11EdgeS004G021082P00LogH3 q11EdgeS004G021082P00LogH2 q11EdgeS004G021082P00LogH3_exact hBridge32
theorem q11EdgeS004G021082P00LogH1_exact : hsum (q11EdgeS004G021082P00LogY ^ 2) 1 5 = q11EdgeS004G021082P00LogH1 := by
  have hBridge1 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt2 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge6 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge8 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogH1 = N3.frac (80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781) (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P00LogH2 = N3.frac (10294942993529615638030417165326920062491177821837905589966643301109878058656) (51467418387623834079402012843715599163357536742622373797982003894086208635655) := rfl
  have hInt19 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51467418387623834079402012843715599163357536742622373797982003894086208635655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933161955067422709561 : Int) * (10294942993529615638030417165326920062491177821837905589966643301109878058656 : Int) * (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) = (9606849131149761430582835608876915462264495517466908325845282959464206825995855209776890010010016 : Int) * 4702286236462085855909689 * 51467418387623834079402012843715599163357536742622373797982003894086208635655 := rfl
  have hBridge23 : ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH2) = N3.frac (9606849131149761430582835608876915462264495517466908325845282959464206825995855209776890010010016) (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 + (9606849131149761430582835608876915462264495517466908325845282959464206825995855209776890010010016 : Int) * 3) * (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) = (80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781 : Int) * 3 * 242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH2)) = N3.frac (80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781) (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781 : Int) * 242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 = (80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781 : Int) * 242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH2)) = q11EdgeS004G021082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 1 4 q11EdgeS004G021082P00LogH2 q11EdgeS004G021082P00LogH1 q11EdgeS004G021082P00LogH2_exact hBridge32
theorem q11EdgeS004G021082P00LogH0_exact : hsum (q11EdgeS004G021082P00LogY ^ 2) 0 6 = q11EdgeS004G021082P00LogH0 := by
  have hBridge1 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt2 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge6 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge8 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P00LogH0 = N3.frac (1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396) (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P00LogH1 = N3.frac (80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781) (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295) := rfl
  have hInt19 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933161955067422709561 : Int) * (80681117885917561032839596589034488928067498578758005101533162038722629809089146403910581292538463781 : Int) * (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) = (75288549703448037800515439203941390554464199970122706690126040247450621635337651132610756080079890491676152674927480910141 : Int) * 4702286236462085855909689 * 242014533110359233814227041260276836037815702249721614579621950267289496806789451646102413207585361295 := rfl
  have hBridge23 : ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH1) = N3.frac (75288549703448037800515439203941390554464199970122706690126040247450621635337651132610756080079890491676152674927480910141) (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 + (75288549703448037800515439203941390554464199970122706690126040247450621635337651132610756080079890491676152674927480910141 : Int) * 1) * (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) = (1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396 : Int) * 1 * 1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH1)) = N3.frac (1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396) (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396 : Int) * 1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 = (1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396 : Int) * 1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P00LogY ^ 2) * q11EdgeS004G021082P00LogH1)) = q11EdgeS004G021082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 0 5 q11EdgeS004G021082P00LogH1 q11EdgeS004G021082P00LogH0 q11EdgeS004G021082P00LogH1_exact hBridge32
theorem q11EdgeS004G021082P00LogP0_exact : (q11EdgeS004G021082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P00LogP0 := by
  have hBridge1 : q11EdgeS004G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P00LogP1_exact : (q11EdgeS004G021082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P00LogP1 := by
  have hBridge1 : q11EdgeS004G021082P00LogP1 = N3.frac (933161955067422709561) (4702286236462085855909689) := rfl
  have hBridge2 : q11EdgeS004G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt4 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge8 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge10 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (933161955067422709561 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 1 * 4702286236462085855909689 := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogP0 * (q11EdgeS004G021082P00LogY ^ 2)) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (933161955067422709561 : Int) * 4702286236462085855909689 = (933161955067422709561 : Int) * 4702286236462085855909689 := rfl
  have hBridge19 : (q11EdgeS004G021082P00LogP0 * (q11EdgeS004G021082P00LogY ^ 2)) = q11EdgeS004G021082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 0 q11EdgeS004G021082P00LogP0 q11EdgeS004G021082P00LogP1 q11EdgeS004G021082P00LogP0_exact hBridge19
theorem q11EdgeS004G021082P00LogP2_exact : (q11EdgeS004G021082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P00LogP2 := by
  have hBridge1 : q11EdgeS004G021082P00LogP2 = N3.frac (870791234385254639935225725274546960812721) (22111495849620767616402343025712997864525724076721) := rfl
  have hBridge2 : q11EdgeS004G021082P00LogP1 = N3.frac (933161955067422709561) (4702286236462085855909689) := rfl
  have hBridge3 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt4 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge8 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge10 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge9.trans hBridge8
  have hInt11 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22111495849620767616402343025712997864525724076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (933161955067422709561 : Int) * (933161955067422709561 : Int) * (22111495849620767616402343025712997864525724076721 : Int) = (870791234385254639935225725274546960812721 : Int) * 4702286236462085855909689 * 4702286236462085855909689 := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogP1 * (q11EdgeS004G021082P00LogY ^ 2)) = N3.frac (870791234385254639935225725274546960812721) (22111495849620767616402343025712997864525724076721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22111495849620767616402343025712997864525724076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22111495849620767616402343025712997864525724076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (870791234385254639935225725274546960812721 : Int) * 22111495849620767616402343025712997864525724076721 = (870791234385254639935225725274546960812721 : Int) * 22111495849620767616402343025712997864525724076721 := rfl
  have hBridge19 : (q11EdgeS004G021082P00LogP1 * (q11EdgeS004G021082P00LogY ^ 2)) = q11EdgeS004G021082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 1 q11EdgeS004G021082P00LogP1 q11EdgeS004G021082P00LogP2 q11EdgeS004G021082P00LogP1_exact hBridge19
theorem q11EdgeS004G021082P00LogP3_exact : (q11EdgeS004G021082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P00LogP3 := by
  have hBridge1 : q11EdgeS004G021082P00LogP3 = N3.frac (812589250734518547458998011132869509619468473954286336497125481) (103974582601260270867478813825688079117894013621459341006024250291083249769) := rfl
  have hBridge2 : q11EdgeS004G021082P00LogP2 = N3.frac (870791234385254639935225725274546960812721) (22111495849620767616402343025712997864525724076721) := rfl
  have hBridge3 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt4 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge8 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge10 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge9.trans hBridge8
  have hInt11 : (22111495849620767616402343025712997864525724076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (103974582601260270867478813825688079117894013621459341006024250291083249769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (870791234385254639935225725274546960812721 : Int) * (933161955067422709561 : Int) * (103974582601260270867478813825688079117894013621459341006024250291083249769 : Int) = (812589250734518547458998011132869509619468473954286336497125481 : Int) * 22111495849620767616402343025712997864525724076721 * 4702286236462085855909689 := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogP2 * (q11EdgeS004G021082P00LogY ^ 2)) = N3.frac (812589250734518547458998011132869509619468473954286336497125481) (103974582601260270867478813825688079117894013621459341006024250291083249769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103974582601260270867478813825688079117894013621459341006024250291083249769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (103974582601260270867478813825688079117894013621459341006024250291083249769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812589250734518547458998011132869509619468473954286336497125481 : Int) * 103974582601260270867478813825688079117894013621459341006024250291083249769 = (812589250734518547458998011132869509619468473954286336497125481 : Int) * 103974582601260270867478813825688079117894013621459341006024250291083249769 := rfl
  have hBridge19 : (q11EdgeS004G021082P00LogP2 * (q11EdgeS004G021082P00LogY ^ 2)) = q11EdgeS004G021082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 2 q11EdgeS004G021082P00LogP2 q11EdgeS004G021082P00LogP3 q11EdgeS004G021082P00LogP2_exact hBridge19
theorem q11EdgeS004G021082P00LogP4_exact : (q11EdgeS004G021082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P00LogP4 := by
  have hBridge1 : q11EdgeS004G021082P00LogP4 = N3.frac (758277373882195482775262916352355893817082612743634336946061206586951760416835423841) (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841) := rfl
  have hBridge2 : q11EdgeS004G021082P00LogP3 = N3.frac (812589250734518547458998011132869509619468473954286336497125481) (103974582601260270867478813825688079117894013621459341006024250291083249769) := rfl
  have hBridge3 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt4 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge8 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge10 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge9.trans hBridge8
  have hInt11 : (103974582601260270867478813825688079117894013621459341006024250291083249769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812589250734518547458998011132869509619468473954286336497125481 : Int) * (933161955067422709561 : Int) * (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 : Int) = (758277373882195482775262916352355893817082612743634336946061206586951760416835423841 : Int) * 103974582601260270867478813825688079117894013621459341006024250291083249769 * 4702286236462085855909689 := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogP3 * (q11EdgeS004G021082P00LogY ^ 2)) = N3.frac (758277373882195482775262916352355893817082612743634336946061206586951760416835423841) (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (758277373882195482775262916352355893817082612743634336946061206586951760416835423841 : Int) * 488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 = (758277373882195482775262916352355893817082612743634336946061206586951760416835423841 : Int) * 488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 := rfl
  have hBridge19 : (q11EdgeS004G021082P00LogP3 * (q11EdgeS004G021082P00LogY ^ 2)) = q11EdgeS004G021082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 3 q11EdgeS004G021082P00LogP3 q11EdgeS004G021082P00LogP4 q11EdgeS004G021082P00LogP3_exact hBridge19
theorem q11EdgeS004G021082P00LogP5_exact : (q11EdgeS004G021082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P00LogP5 := by
  have hBridge1 : q11EdgeS004G021082P00LogP5 = N3.frac (707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801) (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449) := rfl
  have hBridge2 : q11EdgeS004G021082P00LogP4 = N3.frac (758277373882195482775262916352355893817082612743634336946061206586951760416835423841) (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841) := rfl
  have hBridge3 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt4 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge8 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge10 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge9.trans hBridge8
  have hInt11 : (488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (758277373882195482775262916352355893817082612743634336946061206586951760416835423841 : Int) * (933161955067422709561 : Int) * (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 : Int) = (707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801 : Int) * 488918248707796431947933416687427951591546873231760837534589798519776761225837276052732147894111841 * 4702286236462085855909689 := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogP4 * (q11EdgeS004G021082P00LogY ^ 2)) = N3.frac (707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801) (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801 : Int) * 2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 = (707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801 : Int) * 2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 := rfl
  have hBridge19 : (q11EdgeS004G021082P00LogP4 * (q11EdgeS004G021082P00LogY ^ 2)) = q11EdgeS004G021082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 4 q11EdgeS004G021082P00LogP4 q11EdgeS004G021082P00LogP5 q11EdgeS004G021082P00LogP4_exact hBridge19
theorem q11EdgeS004G021082P00LogP6_exact : (q11EdgeS004G021082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P00LogP6 := by
  have hBridge1 : q11EdgeS004G021082P00LogP6 = N3.frac (660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361) (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361) := rfl
  have hBridge2 : q11EdgeS004G021082P00LogP5 = N3.frac (707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801) (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449) := rfl
  have hBridge3 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hInt4 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge8 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge10 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge9.trans hBridge8
  have hInt11 : (2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (707595596695300591544670241726548624574759952271293448329072300339839878695907027659623120231368078043801 : Int) * (933161955067422709561 : Int) * (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 : Int) = (660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361 : Int) * 2299033551653818155262686286105101927725970170601594017927971286816573741764205349104323857175666940839691450399755761527449 * 4702286236462085855909689 := rfl
  have hBridge15 : (q11EdgeS004G021082P00LogP5 * (q11EdgeS004G021082P00LogY ^ 2)) = N3.frac (660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361) (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361 : Int) * 10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 = (660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361 : Int) * 10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 := rfl
  have hBridge19 : (q11EdgeS004G021082P00LogP5 * (q11EdgeS004G021082P00LogY ^ 2)) = q11EdgeS004G021082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00LogY ^ 2) 5 q11EdgeS004G021082P00LogP5 q11EdgeS004G021082P00LogP6 q11EdgeS004G021082P00LogP5_exact hBridge19
def q11EdgeS004G021082P00LogPositive : QI := ⟨((746633344807 : Rat) / 549755813888), ((93329168101 : Rat) / 68719476736)⟩
theorem q11EdgeS004G021082P00LogPositive_exact : logPos q11EdgeS004G021082P00LogArgument q11EdgeS004G021082P00LogK = q11EdgeS004G021082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P00LogArgument q11EdgeS004G021082P00LogK q11EdgeS004G021082P00LogDown q11EdgeS004G021082P00LogUp q11EdgeS004G021082P00LogY q11EdgeS004G021082P00LogH0 q11EdgeS004G021082P00LogP6 q11EdgeS004G021082P00LogPositive
    q11EdgeS004G021082P00LogDown_exact q11EdgeS004G021082P00LogUp_exact q11EdgeS004G021082P00LogY_exact q11EdgeS004G021082P00LogH0_exact q11EdgeS004G021082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P00LogDown = N3.frac (1068963928107) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P00LogUp = N3.frac (267240982027) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G021082P00LogY = N3.frac (-30547699669) (2168475555883) := rfl
  have hBridge7 : q11EdgeS004G021082P00LogH0 = N3.frac (1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396) (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255) := rfl
  have hBridge8 : q11EdgeS004G021082P00LogP6 = N3.frac (660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361) (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1068963928107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068963928106 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2168475555883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2168475555882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-30547699669 : Int) * 1 < (0 : Int) * 2168475555883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30547699668 rfl
  have hBridge16 : q11EdgeS004G021082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082P00LogY) = N3.frac (30547699669) (2168475555883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30547699669) (2168475555883))
  have hInt18 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-30547699669 : Int) * (1138096896618343434892830227061229395614909698647759161581035913014451452794916985457772920058035215606138944100554029436997396 : Int) * (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 : Int) = (-34766242192118096965404032977671512051158647052847042287820728276668671436759854721550887643534005816561994257068503827749181610143061924 : Int) * 2168475555883 * 1138021608068639986855029711622025454224355234447789038874345786974204002173281647806640309301955135715647267947879101956087255 := rfl
  have hBridge22 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0) = N3.frac (-34766242192118096965404032977671512051158647052847042287820728276668671436759854721550887643534005816561994257068503827749181610143061924) (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-34766242192118096965404032977671512051158647052847042287820728276668671436759854721550887643534005816561994257068503827749181610143061924 : Int) * (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 : Int) = (-69532484384236193930808065955343024102317294105694084575641456553337342873519709443101775287068011633123988514137007655498363220286123848 : Int) * 1 * 2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) = N3.frac (-69532484384236193930808065955343024102317294105694084575641456553337342873519709443101775287068011633123988514137007655498363220286123848) (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23442768675726357478959224575999070892823294040278686469879290513513230203559314840045036719718146391362723151827669470753604227457693447475828362471331632972763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30547699669 : Int) * (660301290409286251721110695797176483976192791814834952014730231565965348049218638167652596403657051234026029838588975859481361 : Int) * (23442768675726357478959224575999070892823294040278686469879290513513230203559314840045036719718146391362723151827669470753604227457693447475828362471331632972763 : Int) = (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509 : Int) * 2168475555883 * 10810713827106295034819687446397470170077304782022514589680680136062308363635806148137381189391751663591986598565066740731901077571254796082038553361 := rfl
  have hBridge32 : ((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) = N3.frac (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509) (23442768675726357478959224575999070892823294040278686469879290513513230203559314840045036719718146391362723151827669470753604227457693447475828362471331632972763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2168475555883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-30547699669 : Int) * (-30547699669 : Int) * (4702286236462085855909689 : Int) = (933161955067422709561 : Int) * 2168475555883 * 2168475555883 := rfl
  have hBridge37 : (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) = N3.frac (933161955067422709561) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082P00LogY ^ 2) = (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogY) := pow_two q11EdgeS004G021082P00LogY
  have hBridge39 : (q11EdgeS004G021082P00LogY ^ 2) = N3.frac (933161955067422709561) (4702286236462085855909689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4702286236462085855909689 - (933161955067422709561 : Int) * 1) * (4702286236462085855909689 : Int) = (4701353074507018433200128 : Int) * 1 * 4702286236462085855909689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2)) = N3.frac (4701353074507018433200128) (4702286236462085855909689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23442768675726357478959224575999070892823294040278686469879290513513230203559314840045036719718146391362723151827669470753604227457693447475828362471331632972763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4702286236462085855909689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23438116491926909921160446893410504220503133897657266024110399116855125200383540883511784892144596624836124210526563905006955678689366069180894142636046759755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4701353074507018433200128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509 : Int) * 4702286236462085855909689 * (23438116491926909921160446893410504220503133897657266024110399116855125200383540883511784892144596624836124210526563905006955678689366069180894142636046759755776 : Int) = (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509 : Int) * 23442768675726357478959224575999070892823294040278686469879290513513230203559314840045036719718146391362723151827669470753604227457693447475828362471331632972763 * (4701353074507018433200128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))) = N3.frac (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509) (23438116491926909921160446893410504220503133897657266024110399116855125200383540883511784892144596624836124210526563905006955678689366069180894142636046759755776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23438116491926909921160446893410504220503133897657266024110399116855125200383540883511784892144596624836124210526563905006955678689366069180894142636046759755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509 : Int) * (11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 : Int) = (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509 : Int) * 1 * 23438116491926909921160446893410504220503133897657266024110399116855125200383540883511784892144596624836124210526563905006955678689366069180894142636046759755776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2)))) = N3.frac (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509) (11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G021082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((267240982027 : Int) * 1099511627776 - (1068963928107 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G021082P00LogUp - q11EdgeS004G021082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1068963928107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1068963928107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1068963928107 : Int) = (1 : Int) * 1099511627776 * (1068963928107 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082P00LogUp - q11EdgeS004G021082P00LogDown) / q11EdgeS004G021082P00LogDown) = N3.frac (1) (1068963928107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-69532484384236193930808065955343024102317294105694084575641456553337342873519709443101775287068011633123988514137007655498363220286123848 : Int) * 11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 - (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509 : Int) * 2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165) * (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) = (-54482793206323346461282069190888813566258348466693248814536440174938734517375958936109581330907845335930103022841194382807295321846834634421477723681770605544409 : Int) * 2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 * 11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) = N3.frac (-54482793206323346461282069190888813566258348466693248814536440174938734517375958936109581330907845335930103022841194382807295321846834634421477723681770605544409) (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-54482793206323346461282069190888813566258348466693248814536440174938734517375958936109581330907845335930103022841194382807295321846834634421477723681770605544409 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520) * (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 : Int) = (250446112332925903840549738127616102884809346027474136692809381625551429058311163893924733045018086485028961093157721238018355410747975258445766689377817295702173335402809351543 : Int) * 1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) + ((q11EdgeS004G021082P00LogK : Rat) * L2.lo)) = N3.frac (250446112332925903840549738127616102884809346027474136692809381625551429058311163893924733045018086485028961093157721238018355410747975258445766689377817295702173335402809351543) (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-69532484384236193930808065955343024102317294105694084575641456553337342873519709443101775287068011633123988514137007655498363220286123848 : Int) * 11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 + (20170685510476026506227223882315767770694128350402219572950005577931933014268585988862631985666985094371172993237648581289727761931369509 : Int) * 2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165) * (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) = (-54482793206323346461275412864670356477511293482812084611172111112583101784916885434268863793013136702553778354285924277726152834759066210389652113520333253606439 : Int) * 2467772039163509653515262366844052832435534287616430126613361276996846124194150261317826572412192218619714916384427384285105142941776571165 * 11719058245963454960580223446705252110251566948828633012055199558427562600191770441755892446072298312418062105263281952503477839344683034590447071318023379877888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) = N3.frac (-54482793206323346461275412864670356477511293482812084611172111112583101784916885434268863793013136702553778354285924277726152834759066210389652113520333253606439) (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1068963928107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-54482793206323346461275412864670356477511293482812084611172111112583101784916885434268863793013136702553778354285924277726152834759066210389652113520333253606439 : Int) * 1068963928107 + (1 : Int) * 1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520) * (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) = (-54482793204514450426768233317631919220559014161654659494397843347493220027675839896381592586294003861540847553537148541966879844177075651864837503550380550487079 : Int) * 1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 * 1068963928107 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) + ((q11EdgeS004G021082P00LogUp - q11EdgeS004G021082P00LogDown) / q11EdgeS004G021082P00LogDown)) = N3.frac (-54482793204514450426768233317631919220559014161654659494397843347493220027675839896381592586294003861540847553537148541966879844177075651864837503550380550487079) (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-54482793204514450426768233317631919220559014161654659494397843347493220027675839896381592586294003861540847553537148541966879844177075651864837503550380550487079 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520) * (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 : Int) = (250446112333098413609835047451348940035639691948270657165957881488275634398093719940792970006638143182890508561010113843221829071446545703209216158669040388398570881554442396297 : Int) * 1933644610583970068495736868706366598191508546556724446989107927140547829031642122889722253601929221548980247368441522163073843491872700707423766767473857679851520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) + ((q11EdgeS004G021082P00LogUp - q11EdgeS004G021082P00LogDown) / q11EdgeS004G021082P00LogDown)) + ((q11EdgeS004G021082P00LogK : Rat) * L2.hi)) = N3.frac (250446112333098413609835047451348940035639691948270657165957881488275634398093719940792970006638143182890508561010113843221829071446545703209216158669040388398570881554442396297) (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1493266689614 : Int) * 184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 ≤ (250446112332925903840549738127616102884809346027474136692809381625551429058311163893924733045018086485028961093157721238018355410747975258445766689377817295702173335402809351543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137934246987712465405536617446155021332248351692837363881679960538665983676304473040864333019626828472545350335724477705459598103027631900782205162827659181646118758438947258368 rfl
  have hInt115 : (250446112332925903840549738127616102884809346027474136692809381625551429058311163893924733045018086485028961093157721238018355410747975258445766689377817295702173335402809351543 : Int) * 1099511627776 < ((1493266689614 : Int)+1) * 184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46472473229417248463151667304436885996501166373256505040468546306860504535483906903910509586147976744146644080363771707370167549807517931697630992822847570353881241561052741631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) + ((q11EdgeS004G021082P00LogK : Rat) * L2.lo))) = N3.frac (1493266689614) 1099511627776 := root129_rdn_cert (1493266689614 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1493266689616 : Int)-1) * 184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 < (250446112333098413609835047451348940035639691948270657165957881488275634398093719940792970006638143182890508561010113843221829071446545703209216158669040388398570881554442396297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143204024004735414238009856947762787395642629535160278795935012593528864446563061758246468329013497912528580163132880656856539448257103317418396647754155370040252316540544745471 rfl
  have hInt119 : (250446112333098413609835047451348940035639691948270657165957881488275634398093719940792970006638143182890508561010113843221829071446545703209216158669040388398570881554442396297 : Int) * 1099511627776 ≤ (1493266689616 : Int) * 184406720217129713868688284750591907328749518066093868922148506845526488211788379944774842605774805216691994416088249412829765652835149832479836155650506752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41202696212394299630678427802829119933106888530933590126213494251997623765225318186528374276761307304163414252955368755973226204578046515061439507896351381959747683459455254528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) + ((q11EdgeS004G021082P00LogUp - q11EdgeS004G021082P00LogDown) / q11EdgeS004G021082P00LogDown)) + ((q11EdgeS004G021082P00LogK : Rat) * L2.hi))) = N3.frac (1493266689616) 1099511627776 := root129_rup_cert (1493266689616 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082P00LogPositive.lo = N3.frac (746633344807) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G021082P00LogPositive.hi = N3.frac (93329168101) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1493266689614 : Int) * 549755813888 = (746633344807 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) + ((q11EdgeS004G021082P00LogK : Rat) * L2.lo))) = q11EdgeS004G021082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1493266689616 : Int) * 68719476736 = (93329168101 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082P00LogY * q11EdgeS004G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P00LogY) * q11EdgeS004G021082P00LogP6) / ((1 : Rat) - (q11EdgeS004G021082P00LogY ^ 2))))) + ((q11EdgeS004G021082P00LogUp - q11EdgeS004G021082P00LogDown) / q11EdgeS004G021082P00LogDown)) + ((q11EdgeS004G021082P00LogK : Rat) * L2.hi))) = q11EdgeS004G021082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082P00LogValue : QI := ⟨((746633344807 : Rat) / 549755813888), ((93329168101 : Rat) / 68719476736)⟩
theorem q11EdgeS004G021082P00LogValue_exact : logI q11EdgeS004G021082P00LogArgument = q11EdgeS004G021082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P00LogArgument q11EdgeS004G021082P00LogK q11EdgeS004G021082P00LogPositive q11EdgeS004G021082P00LogValue q11EdgeS004G021082P00LogK_exact q11EdgeS004G021082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P00LogArgument = N3.frac (8135464588292286873032114012612993116979521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (8135464588292286873032114012612993116979521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8135464588292286873032114012612993116979520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P00LogPositive.lo = N3.frac (746633344807) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G021082P00LogPositive.hi = N3.frac (93329168101) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G021082P00LogValue.lo = N3.frac (746633344807) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G021082P00LogValue.hi = N3.frac (93329168101) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746633344807 : Int) * 549755813888 = (746633344807 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G021082P00LogPositive.lo = q11EdgeS004G021082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93329168101 : Int) * 68719476736 = (93329168101 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G021082P00LogPositive.hi = q11EdgeS004G021082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P00AtanMagnitude : Rat := ((2616912503804904051039 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082P00AtanReduced : Rat := ((1134563147525000000000 : Rat) / 2616912503804904051039)
def q11EdgeS004G021082P00AtanRatio : Rat := ((-347786208754904051039 : Rat) / 6368388155134808102078)
def q11EdgeS004G021082P00AtanDown : Rat := ((-60045802987 : Rat) / 1099511627776)
def q11EdgeS004G021082P00AtanUp : Rat := ((-30022901493 : Rat) / 549755813888)
def q11EdgeS004G021082P00AtanIndex : Nat := 2
theorem q11EdgeS004G021082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P00AtanArgument = q11EdgeS004G021082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P00AtanArgument = N3.frac (2616912503804904051039) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (2616912503804904051039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2616912503804904051039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P00AtanMagnitude = N3.frac (2616912503804904051039) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2616912503804904051039 : Int) * 1134563147525000000000 = (2616912503804904051039 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082P00AtanArgument = q11EdgeS004G021082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P00AtanMagnitude = q11EdgeS004G021082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P00AtanMagnitude = N3.frac (2616912503804904051039) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (2616912503804904051039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1482349356279904051038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (2616912503804904051039 : Int) = (1134563147525000000000 : Int) * 1 * (2616912503804904051039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P00AtanMagnitude) = N3.frac (1134563147525000000000) (2616912503804904051039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P00AtanReduced = N3.frac (1134563147525000000000) (2616912503804904051039) := rfl
  have hInt14 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 2616912503804904051039 = (1134563147525000000000 : Int) * 2616912503804904051039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P00AtanMagnitude) = q11EdgeS004G021082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P00AtanIndex_exact : atIdx q11EdgeS004G021082P00AtanReduced = q11EdgeS004G021082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P00AtanReduced = N3.frac (1134563147525000000000) (2616912503804904051039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2616912503804904051039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616912503804904051038 rfl
  have hInt12 : (1 : Int) * 2616912503804904051039 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6459592676395095948961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2616912503804904051039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616912503804904051038 rfl
  have hInt24 : (3 : Int) * 2616912503804904051039 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1225767668785287846883 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2616912503804904051039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616912503804904051038 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1134563147525000000000 : Int) * 8 < (5 : Int) * 2616912503804904051039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4008057338824520255194 rfl
  have hBridge37 : q11EdgeS004G021082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G021082P00AtanIndex]
theorem q11EdgeS004G021082P00AtanRatio_exact : (q11EdgeS004G021082P00AtanReduced - (q11EdgeS004G021082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P00AtanReduced * ((q11EdgeS004G021082P00AtanIndex : Rat) / 4)) = q11EdgeS004G021082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P00AtanReduced = N3.frac (1134563147525000000000) (2616912503804904051039) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G021082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5233825007609808102078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 2 - (1 : Int) * 2616912503804904051039) * (5233825007609808102078 : Int) = (-347786208754904051039 : Int) * 2616912503804904051039 * 2 := rfl
  have hBridge16 : (q11EdgeS004G021082P00AtanReduced - ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-347786208754904051039) (5233825007609808102078) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (2616912503804904051039 : Int) = (567281573762500000000 : Int) * 2616912503804904051039 * 2 := rfl
  have hBridge22 : (q11EdgeS004G021082P00AtanReduced * ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (567281573762500000000) (2616912503804904051039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2616912503804904051039 + (567281573762500000000 : Int) * 1) * (2616912503804904051039 : Int) = (3184194077567404051039 : Int) * 1 * 2616912503804904051039 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P00AtanReduced * ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3184194077567404051039) (2616912503804904051039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5233825007609808102078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2616912503804904051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6368388155134808102078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3184194077567404051039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-347786208754904051039 : Int) * 2616912503804904051039 * (6368388155134808102078 : Int) = (-347786208754904051039 : Int) * 5233825007609808102078 * (3184194077567404051039 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P00AtanReduced - ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P00AtanReduced * ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-347786208754904051039) (6368388155134808102078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P00AtanRatio = N3.frac (-347786208754904051039) (6368388155134808102078) := rfl
  have hInt35 : (6368388155134808102078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6368388155134808102078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-347786208754904051039 : Int) * 6368388155134808102078 = (-347786208754904051039 : Int) * 6368388155134808102078 := rfl
  have hBridge38 : ((q11EdgeS004G021082P00AtanReduced - ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P00AtanReduced * ((q11EdgeS004G021082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P00AtanDown_exact : rdn q11EdgeS004G021082P00AtanRatio = q11EdgeS004G021082P00AtanDown := by
  have hBridge1 : q11EdgeS004G021082P00AtanRatio = N3.frac (-347786208754904051039) (6368388155134808102078) := rfl
  have hInt2 : 0 < (6368388155134808102078 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-60045802987 : Int) * 6368388155134808102078 ≤ (-347786208754904051039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1820784342839499247722 rfl
  have hInt4 : (-347786208754904051039 : Int) * 1099511627776 < ((-60045802987 : Int)+1) * 6368388155134808102078 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4547603812295308854355 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P00AtanRatio) = N3.frac (-60045802987) 1099511627776 := root129_rdn_cert (-60045802987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60045802987 : Int) * 1099511627776 = (-60045802987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P00AtanRatio) = q11EdgeS004G021082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P00AtanUp_exact : rup q11EdgeS004G021082P00AtanRatio = q11EdgeS004G021082P00AtanUp := by
  have hBridge1 : q11EdgeS004G021082P00AtanRatio = N3.frac (-347786208754904051039) (6368388155134808102078) := rfl
  have hInt2 : 0 < (6368388155134808102078 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-60045802986 : Int)-1) * 6368388155134808102078 < (-347786208754904051039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1820784342839499247721 rfl
  have hInt4 : (-347786208754904051039 : Int) * 1099511627776 ≤ (-60045802986 : Int) * 6368388155134808102078 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4547603812295308854356 rfl
  have hBridge5 : (rup q11EdgeS004G021082P00AtanRatio) = N3.frac (-60045802986) 1099511627776 := root129_rup_cert (-60045802986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P00AtanUp = N3.frac (-30022901493) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60045802986 : Int) * 549755813888 = (-30022901493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P00AtanRatio) = q11EdgeS004G021082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P00AtanH0 : Rat := ((8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G021082P00AtanH1 : Rat := ((2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G021082P00AtanH2 : Rat := ((1221822677884597253446705147852420498653761202777500952203768592704756136013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G021082P00AtanH3 : Rat := ((144353854998175944794162169505593466082127900609679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G021082P00AtanH4 : Rat := ((13265734529653738358668415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P00AtanP1 : Rat := ((3605498456353618122169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082P00AtanP2 : Rat := ((12999619118768323123112943518454329809264561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082P00AtanP3 : Rat := ((46870106665904170543783900776358514122512129085557349999740152809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082P00AtanP4 : Rat := ((168990097233046913844631296893016210559441395253167523219675638599717568378267690522721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082P00AtanP5 : Rat := ((609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082P00AtanP6 : Rat := ((2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082P00AtanH6_exact : hsum (-q11EdgeS004G021082P00AtanDown ^ 2) 6 0 = q11EdgeS004G021082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge8 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (-3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P00AtanH5_exact : hsum (-q11EdgeS004G021082P00AtanDown ^ 2) 5 1 = q11EdgeS004G021082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge8 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (-3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3605498456353618122169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH6)) = q11EdgeS004G021082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P00AtanDown ^ 2) 5 0 q11EdgeS004G021082P00AtanH6 q11EdgeS004G021082P00AtanH5 q11EdgeS004G021082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9717c0f0cd19b9c : q11EdgeS004G021082P00AtanH4 = N3.frac (13265734529653738358668415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanH4_exact : hsum (-q11EdgeS004G021082P00AtanDown ^ 2) 4 2 = q11EdgeS004G021082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge8 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (-3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P00AtanH4 = N3.frac (13265734529653738358668415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9717c0f0cd19b9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3605498456353618122169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3605498456353618122169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH5) = N3.frac (-3605498456353618122169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3605498456353618122169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265734529653738358668415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH5)) = N3.frac (13265734529653738358668415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265734529653738358668415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265734529653738358668415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH5)) = q11EdgeS004G021082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P00AtanDown ^ 2) 4 1 q11EdgeS004G021082P00AtanH5 q11EdgeS004G021082P00AtanH4 q11EdgeS004G021082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4882f9fc7f22db7 : q11EdgeS004G021082P00AtanH3 = N3.frac (144353854998175944794162169505593466082127900609679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanH3_exact : hsum (-q11EdgeS004G021082P00AtanDown ^ 2) 3 3 = q11EdgeS004G021082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge8 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (-3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P00AtanH3 = N3.frac (144353854998175944794162169505593466082127900609679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4882f9fc7f22db7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P00AtanH4 = N3.frac (13265734529653738358668415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9717c0f0cd19b9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3605498456353618122169 : Int) * (13265734529653738358668415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-47829585369063444000375561902650409115631592135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH4) = N3.frac (-47829585369063444000375561902650409115631592135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-47829585369063444000375561902650409115631592135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144353854998175944794162169505593466082127900609679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH4)) = N3.frac (144353854998175944794162169505593466082127900609679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144353854998175944794162169505593466082127900609679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144353854998175944794162169505593466082127900609679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH4)) = q11EdgeS004G021082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P00AtanDown ^ 2) 3 2 q11EdgeS004G021082P00AtanH4 q11EdgeS004G021082P00AtanH3 q11EdgeS004G021082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ba16dbbd6712a16 : q11EdgeS004G021082P00AtanH2 = N3.frac (1221822677884597253446705147852420498653761202777500952203768592704756136013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanH2_exact : hsum (-q11EdgeS004G021082P00AtanDown ^ 2) 2 4 = q11EdgeS004G021082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge8 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (-3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P00AtanH2 = N3.frac (1221822677884597253446705147852420498653761202777500952203768592704756136013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ba16dbbd6712a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P00AtanH3 = N3.frac (144353854998175944794162169505593466082127900609679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4882f9fc7f22db7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3605498456353618122169 : Int) * (144353854998175944794162169505593466082127900609679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-520467601364617390904004032484406562937027551460597154900900958205873751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH3) = N3.frac (-520467601364617390904004032484406562937027551460597154900900958205873751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-520467601364617390904004032484406562937027551460597154900900958205873751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221822677884597253446705147852420498653761202777500952203768592704756136013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH3)) = N3.frac (1221822677884597253446705147852420498653761202777500952203768592704756136013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221822677884597253446705147852420498653761202777500952203768592704756136013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221822677884597253446705147852420498653761202777500952203768592704756136013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH3)) = q11EdgeS004G021082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P00AtanDown ^ 2) 2 3 q11EdgeS004G021082P00AtanH3 q11EdgeS004G021082P00AtanH2 q11EdgeS004G021082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e157ec4c8707b47 : q11EdgeS004G021082P00AtanH1 = N3.frac (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanH1_exact : hsum (-q11EdgeS004G021082P00AtanDown ^ 2) 1 5 = q11EdgeS004G021082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge8 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (-3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P00AtanH1 = N3.frac (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e157ec4c8707b47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P00AtanH2 = N3.frac (1221822677884597253446705147852420498653761202777500952203768592704756136013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ba16dbbd6712a16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3605498456353618122169 : Int) * (1221822677884597253446705147852420498653761202777500952203768592704756136013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4405279779050759384460986334921832661062684535082288223744344172219197184248673153379997414572197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH2) = N3.frac (-4405279779050759384460986334921832661062684535082288223744344172219197184248673153379997414572197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4405279779050759384460986334921832661062684535082288223744344172219197184248673153379997414572197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH2)) = N3.frac (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH2)) = q11EdgeS004G021082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P00AtanDown ^ 2) 1 4 q11EdgeS004G021082P00AtanH2 q11EdgeS004G021082P00AtanH1 q11EdgeS004G021082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c99c9f3e4b56476 : q11EdgeS004G021082P00AtanH0 = N3.frac (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanH0_exact : hsum (-q11EdgeS004G021082P00AtanDown ^ 2) 0 6 = q11EdgeS004G021082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge8 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (-3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P00AtanH0 = N3.frac (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c99c9f3e4b56476
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P00AtanH1 = N3.frac (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e157ec4c8707b47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3605498456353618122169 : Int) * (2462659746709600385781789084290910859705061038786851661065088712862444586092391162123141212997173083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8879115915285656386485878961313087182484404145855222870792543627961966416667490299719843141620271518000933049915932377027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH1) = N3.frac (-8879115915285656386485878961313087182484404145855222870792543627961966416667490299719843141620271518000933049915932377027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8879115915285656386485878961313087182484404145855222870792543627961966416667490299719843141620271518000933049915932377027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH1)) = N3.frac (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P00AtanDown ^ 2)) * q11EdgeS004G021082P00AtanH1)) = q11EdgeS004G021082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P00AtanDown ^ 2) 0 5 q11EdgeS004G021082P00AtanH1 q11EdgeS004G021082P00AtanH0 q11EdgeS004G021082P00AtanH1_exact hBridge33
theorem q11EdgeS004G021082P00AtanP0_exact : (q11EdgeS004G021082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c697d2d446ced9d5 : q11EdgeS004G021082P00AtanP1 = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanP1_exact : (q11EdgeS004G021082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P00AtanP1 = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c697d2d446ced9d5
  have hBridge2 : q11EdgeS004G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge10 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3605498456353618122169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00AtanP0 * (q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3605498456353618122169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3605498456353618122169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P00AtanP0 * (q11EdgeS004G021082P00AtanDown ^ 2)) = q11EdgeS004G021082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00AtanDown ^ 2) 0 q11EdgeS004G021082P00AtanP0 q11EdgeS004G021082P00AtanP1 q11EdgeS004G021082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb18fb1750717d19 : q11EdgeS004G021082P00AtanP2 = N3.frac (12999619118768323123112943518454329809264561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanP2_exact : (q11EdgeS004G021082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P00AtanP2 = N3.frac (12999619118768323123112943518454329809264561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb18fb1750717d19
  have hBridge2 : q11EdgeS004G021082P00AtanP1 = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c697d2d446ced9d5
  have hBridge3 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge10 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3605498456353618122169 : Int) * (3605498456353618122169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12999619118768323123112943518454329809264561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00AtanP1 * (q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (12999619118768323123112943518454329809264561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12999619118768323123112943518454329809264561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12999619118768323123112943518454329809264561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P00AtanP1 * (q11EdgeS004G021082P00AtanDown ^ 2)) = q11EdgeS004G021082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00AtanDown ^ 2) 1 q11EdgeS004G021082P00AtanP1 q11EdgeS004G021082P00AtanP2 q11EdgeS004G021082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_820e35b7ec2ee2bd : q11EdgeS004G021082P00AtanP3 = N3.frac (46870106665904170543783900776358514122512129085557349999740152809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanP3_exact : (q11EdgeS004G021082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P00AtanP3 = N3.frac (46870106665904170543783900776358514122512129085557349999740152809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_820e35b7ec2ee2bd
  have hBridge2 : q11EdgeS004G021082P00AtanP2 = N3.frac (12999619118768323123112943518454329809264561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb18fb1750717d19
  have hBridge3 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge10 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12999619118768323123112943518454329809264561 : Int) * (3605498456353618122169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (46870106665904170543783900776358514122512129085557349999740152809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00AtanP2 * (q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (46870106665904170543783900776358514122512129085557349999740152809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46870106665904170543783900776358514122512129085557349999740152809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (46870106665904170543783900776358514122512129085557349999740152809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P00AtanP2 * (q11EdgeS004G021082P00AtanDown ^ 2)) = q11EdgeS004G021082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00AtanDown ^ 2) 2 q11EdgeS004G021082P00AtanP2 q11EdgeS004G021082P00AtanP3 q11EdgeS004G021082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6460eb0547833684 : q11EdgeS004G021082P00AtanP4 = N3.frac (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanP4_exact : (q11EdgeS004G021082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P00AtanP4 = N3.frac (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6460eb0547833684
  have hBridge2 : q11EdgeS004G021082P00AtanP3 = N3.frac (46870106665904170543783900776358514122512129085557349999740152809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_820e35b7ec2ee2bd
  have hBridge3 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge10 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46870106665904170543783900776358514122512129085557349999740152809 : Int) * (3605498456353618122169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00AtanP3 * (q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P00AtanP3 * (q11EdgeS004G021082P00AtanDown ^ 2)) = q11EdgeS004G021082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00AtanDown ^ 2) 3 q11EdgeS004G021082P00AtanP3 q11EdgeS004G021082P00AtanP4 q11EdgeS004G021082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f3fedeacc00c3e3c : q11EdgeS004G021082P00AtanP5 = N3.frac (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanP5_exact : (q11EdgeS004G021082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P00AtanP5 = N3.frac (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3fedeacc00c3e3c
  have hBridge2 : q11EdgeS004G021082P00AtanP4 = N3.frac (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6460eb0547833684
  have hBridge3 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge10 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168990097233046913844631296893016210559441395253167523219675638599717568378267690522721 : Int) * (3605498456353618122169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00AtanP4 * (q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P00AtanP4 * (q11EdgeS004G021082P00AtanDown ^ 2)) = q11EdgeS004G021082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00AtanDown ^ 2) 4 q11EdgeS004G021082P00AtanP4 q11EdgeS004G021082P00AtanP5 q11EdgeS004G021082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_25429b809223b620 : q11EdgeS004G021082P00AtanP6 = N3.frac (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanP6_exact : (q11EdgeS004G021082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P00AtanP6 = N3.frac (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_25429b809223b620
  have hBridge2 : q11EdgeS004G021082P00AtanP5 = N3.frac (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3fedeacc00c3e3c
  have hBridge3 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60045802987 : Int) * (-60045802987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3605498456353618122169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P00AtanDown ^ 2) = (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanDown) := pow_two q11EdgeS004G021082P00AtanDown
  have hBridge10 : (q11EdgeS004G021082P00AtanDown ^ 2) = N3.frac (3605498456353618122169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609293534712798480891089937281066791784512363276287209220915073702214099018826601318038273810625038048301849 : Int) * (3605498456353618122169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P00AtanP5 * (q11EdgeS004G021082P00AtanDown ^ 2)) = N3.frac (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P00AtanP5 * (q11EdgeS004G021082P00AtanDown ^ 2)) = q11EdgeS004G021082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P00AtanDown ^ 2) 5 q11EdgeS004G021082P00AtanP5 q11EdgeS004G021082P00AtanP6 q11EdgeS004G021082P00AtanP5_exact hBridge19
def q11EdgeS004G021082P00AtanSeries : QI := ⟨((-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483 : Rat) / (45045 * 2 ^ 520)), ((-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G021082P00AtanShifted : QI := ⟨((6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G021082P00AtanPositive : QI := ⟨((3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401 : Rat) / (859165191650390625 * 2 ^ 520)), ((17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G021082P00AtanValue : QI := ⟨((638654552483 : Rat) / 549755813888), ((159663638121 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_61307f688c541165 : q11EdgeS004G021082P00AtanSeries.lo = N3.frac (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcc5d8d0c14a626c : q11EdgeS004G021082P00AtanSeries.hi = N3.frac (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanSeries_exact : atser q11EdgeS004G021082P00AtanRatio = q11EdgeS004G021082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P00AtanRatio q11EdgeS004G021082P00AtanDown q11EdgeS004G021082P00AtanUp q11EdgeS004G021082P00AtanH0 q11EdgeS004G021082P00AtanP6 q11EdgeS004G021082P00AtanSeries
    q11EdgeS004G021082P00AtanDown_exact q11EdgeS004G021082P00AtanUp_exact q11EdgeS004G021082P00AtanH0_exact q11EdgeS004G021082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P00AtanDown = N3.frac (-60045802987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P00AtanUp = N3.frac (-30022901493) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082P00AtanH0 = N3.frac (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c99c9f3e4b56476
  have hBridge7 : q11EdgeS004G021082P00AtanP6 = N3.frac (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_25429b809223b620
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-60045802987 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60045802986 rfl
  have hBridge11 : q11EdgeS004G021082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-60045802987 : Int) * (8938616711655852606771274052029123057369946168007404249087442126785382043871687249092001305974057314407403557835654132170813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-536726418044393112171698303899125910689214885978968197897971224480719325837846723266258305056064951633953270688002548144601096029618431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanH0) = N3.frac (-536726418044393112171698303899125910689214885978968197897971224480719325837846723266258305056064951633953270688002548144601096029618431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082P00AtanDown) = N3.frac (60045802987) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-60045802987) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (60045802987 : Int) * (2196806898873234561886822488567646209236955634973469212657683300591472747636213610376548249309022925809877047866259820562670590481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (131909034250224674790495402139973944102159617657276419315153258139155473176743652395318195063109349484646194634870605910060089762601083566747 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082P00AtanDown) * q11EdgeS004G021082P00AtanP6) = N3.frac (131909034250224674790495402139973944102159617657276419315153258139155473176743652395318195063109349484646194634870605910060089762601083566747) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (131909034250224674790495402139973944102159617657276419315153258139155473176743652395318195063109349484646194634870605910060089762601083566747 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (131909034250224674790495402139973944102159617657276419315153258139155473176743652395318195063109349484646194634870605910060089762601083566747 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082P00AtanDown) * q11EdgeS004G021082P00AtanP6) / (13 : Rat)) = N3.frac (131909034250224674790495402139973944102159617657276419315153258139155473176743652395318195063109349484646194634870605910060089762601083566747) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-536726418044393112171698303899125910689214885978968197897971224480719325837846723266258305056064951633953270688002548144601096029618431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (131909034250224674790495402139973944102159617657276419315153258139155473176743652395318195063109349484646194634870605910060089762601083566747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanH0) - (((-q11EdgeS004G021082P00AtanDown) * q11EdgeS004G021082P00AtanP6) / (13 : Rat))) = N3.frac (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-536726418044393112171698303899125910689214885978968197897971224480719325837846723266258305056064951633953270688002548144601096029618431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (131909034250224674790495402139973944102159617657276419315153258139155473176743652395318195063109349484646194634870605910060089762601083566747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8435211522960846022060031986685472881554336541900116093860908460632402731326328524998782758488145796483786450668171138802432161816073742505630261403977089909773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanH0) + (((-q11EdgeS004G021082P00AtanDown) * q11EdgeS004G021082P00AtanP6) / (13 : Rat))) = N3.frac (-8435211522960846022060031986685472881554336541900116093860908460632402731326328524998782758488145796483786450668171138802432161816073742505630261403977089909773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30022901493 : Int) * 1099511627776 - (-60045802987 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G021082P00AtanUp - q11EdgeS004G021082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8435211522960846022060031986685472881554336541900116093860908460632402731326328524998782758488145796483786450668171138802432161816073742505630261403977089909773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanH0) + (((-q11EdgeS004G021082P00AtanDown) * q11EdgeS004G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P00AtanUp - q11EdgeS004G021082P00AtanDown)) = N3.frac (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082P00AtanSeries.lo = N3.frac (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61307f688c541165
  have hBridge53 : q11EdgeS004G021082P00AtanSeries.hi = N3.frac (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcc5d8d0c14a626c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanH0) - (((-q11EdgeS004G021082P00AtanDown) * q11EdgeS004G021082P00AtanP6) / (13 : Rat))) = q11EdgeS004G021082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082P00AtanDown * q11EdgeS004G021082P00AtanH0) + (((-q11EdgeS004G021082P00AtanDown) * q11EdgeS004G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P00AtanUp - q11EdgeS004G021082P00AtanDown)) = q11EdgeS004G021082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_833e1a3742b8835b : q11EdgeS004G021082P00AtanShifted.lo = N3.frac (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12687cde6f89c35c : q11EdgeS004G021082P00AtanShifted.hi = N3.frac (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanShifted_exact : atanS q11EdgeS004G021082P00AtanReduced = q11EdgeS004G021082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P00AtanReduced q11EdgeS004G021082P00AtanRatio q11EdgeS004G021082P00AtanIndex q11EdgeS004G021082P00AtanSeries q11EdgeS004G021082P00AtanShifted
    q11EdgeS004G021082P00AtanIndex_exact q11EdgeS004G021082P00AtanRatio_exact q11EdgeS004G021082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P00AtanSeries.lo = N3.frac (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61307f688c541165
  have hBridge9 : q11EdgeS004G021082P00AtanSeries.hi = N3.frac (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcc5d8d0c14a626c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8435211522960846936189639340742469179687473371919548721827058825557988585338407429346211873321656896038878238015963067400560981469372699222052316229486207466483 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G021082P00AtanSeries.lo) = N3.frac (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8435211522820226858611048116622888834338303365657670490524564835141952006080003655023646416129826608071291454827276734690068400487748288441156720592355248931853 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G021082P00AtanSeries.hi) = N3.frac (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P00AtanShifted.lo = N3.frac (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_833e1a3742b8835b
  have hBridge21 : q11EdgeS004G021082P00AtanShifted.hi = N3.frac (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12687cde6f89c35c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G021082P00AtanSeries.lo) = q11EdgeS004G021082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G021082P00AtanSeries.hi) = q11EdgeS004G021082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2a59789fddf3d8c6 : q11EdgeS004G021082P00AtanPositive.lo = N3.frac (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bff27a48dc75764 : q11EdgeS004G021082P00AtanPositive.hi = N3.frac (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P00AtanPositive_exact : atanP q11EdgeS004G021082P00AtanMagnitude = q11EdgeS004G021082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P00AtanMagnitude q11EdgeS004G021082P00AtanReduced q11EdgeS004G021082P00AtanShifted q11EdgeS004G021082P00AtanPositive
    q11EdgeS004G021082P00AtanReduced_exact q11EdgeS004G021082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P00AtanMagnitude = N3.frac (2616912503804904051039) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (2616912503804904051039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1482349356279904051038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P00AtanShifted.lo = N3.frac (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_833e1a3742b8835b
  have hBridge24 : q11EdgeS004G021082P00AtanShifted.hi = N3.frac (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12687cde6f89c35c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1206406793909522297301626558065490575582500510594444610660027645933788145833410377027963516342448961748172804808765007508356530935210244187245563685853897914540520848246189031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P00AtanShifted.hi) = N3.frac (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6032033969534200910857612119491970089573378839764101857503319987885463501446649112466966796119221127443417092901448715470233359521962338641950944305519320138641677941927257213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P00AtanShifted.lo) = N3.frac (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P00AtanPositive.lo = N3.frac (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a59789fddf3d8c6
  have hBridge46 : q11EdgeS004G021082P00AtanPositive.hi = N3.frac (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bff27a48dc75764
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P00AtanShifted.hi) = q11EdgeS004G021082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P00AtanShifted.lo) = q11EdgeS004G021082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P00AtanValue_exact : atanI q11EdgeS004G021082P00AtanArgument = q11EdgeS004G021082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P00AtanArgument q11EdgeS004G021082P00AtanMagnitude q11EdgeS004G021082P00AtanPositive q11EdgeS004G021082P00AtanValue
    q11EdgeS004G021082P00AtanMagnitude_exact q11EdgeS004G021082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P00AtanArgument = N3.frac (2616912503804904051039) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (2616912503804904051039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2616912503804904051039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P00AtanPositive.lo = N3.frac (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a59789fddf3d8c6
  have hBridge10 : q11EdgeS004G021082P00AtanPositive.hi = N3.frac (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bff27a48dc75764
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1277309104966 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191448919169098625280488891896048630867026479159785759199106151698254407084510150259242340934959781090763697128802134101208212914366386282844134979013128634081172486331826176 rfl
  have hInt13 : (3425867801782577088692967167507589115803386052191940700917528819400735285003529953493757673197528508549162560390805611373689312156736174894175190709869090914156463098183013401 : Int) * 1099511627776 < ((1277309104966 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2757548679484535585414393705975935445364946340120411309646391041819552530096461156235095685241447274086470116601716733870995613507821764318899535526255709765918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P00AtanPositive.lo) = N3.frac (1277309104966) 1099511627776 := root129_rdn_cert (1277309104966 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1277309104968 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 957340546555923715264514401181791019564016485759380514293362678399533644707641337109227314272961605117531974767893151537537134355689032831001070165406651005000089241839992831 rfl
  have hInt17 : (17129339008926296019189081448339769222623426039114624302290261659269158579459189969979584325010190506705618183750814555319426701281032728464457923333650327769886833552850475907 : Int) * 1099511627776 ≤ (1277309104968 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13787647446712247338209898588178129361595847610641604829934123289189501041197215195362462816609073670768637093884701188323481997755251720177717282360937540994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G021082P00AtanPositive.hi) = N3.frac (1277309104968) 1099511627776 := root129_rup_cert (1277309104968 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P00AtanValue.lo = N3.frac (638654552483) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G021082P00AtanValue.hi = N3.frac (159663638121) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277309104966 : Int) * 549755813888 = (638654552483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P00AtanPositive.lo) = q11EdgeS004G021082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1277309104968 : Int) * 137438953472 = (159663638121 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P00AtanPositive.hi) = q11EdgeS004G021082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P00 : EV := ⟨⟨((363486552997 : Rat) / 1099511627776), ((363486553001 : Rat) / 1099511627776)⟩, ⟨((746633344807 : Rat) / 1099511627776), ((93329168101 : Rat) / 137438953472)⟩, ⟨((638654552483 : Rat) / 549755813888), ((159663638121 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G021082P00AtU_exact : edge q11EdgeS004G021082P00U q11EdgeS004G021082Y = q11EdgeS004G021082P00 := by
  refine q11Edge082_exact q11EdgeS004G021082P00U q11EdgeS004G021082Y q11EdgeS004G021082P00LogArgument q11EdgeS004G021082P00AtanArgument q11EdgeS004G021082P00LogValue q11EdgeS004G021082P00AtanValue q11EdgeS004G021082P00
    q11EdgeS004G021082P00LogArgument_exact q11EdgeS004G021082P00AtanArgument_exact q11EdgeS004G021082P00LogValue_exact q11EdgeS004G021082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P00U = N3.frac (2616912503804904051039) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (2616912503804904051039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2616912503804904051039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P00LogValue.lo = N3.frac (746633344807) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G021082P00LogValue.hi = N3.frac (93329168101) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746633344807 : Int) * (1099511627776 : Int) = (746633344807 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.lo) = N3.frac (746633344807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93329168101 : Int) * (137438953472 : Int) = (93329168101 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.hi) = N3.frac (93329168101) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P00AtanValue.lo = N3.frac (638654552483) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G021082P00AtanValue.hi = N3.frac (159663638121) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746633344807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-352878282969 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.lo) - (1 : Rat)) = N3.frac (-352878282969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2616912503804904051039 : Int) * (-352878282969 : Int) * (1590301243526372197177942343680000 : Int) = (-923451591022781220892434660454791 : Int) * 1446370555210134805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.lo) - (1 : Rat))) = N3.frac (-923451591022781220892434660454791) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (638654552483 : Int) * (2484845693009956558090534912 : Int) = (2264355997644633700170546875 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.lo) = N3.frac (2264355997644633700170546875) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-923451591022781220892434660454791 : Int) * 2484845693009956558090534912 + (2264355997644633700170546875 : Int) * 1590301243526372197177942343680000) * (1590301243526372197177942343680000 : Int) = (525736247469784347216715339545209 : Int) * 1590301243526372197177942343680000 * 2484845693009956558090534912 := rfl
  have hBridge57 : ((q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.lo)) = N3.frac (525736247469784347216715339545209) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93329168101 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-44109785371 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.hi) - (1 : Rat)) = N3.frac (-44109785371) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2616912503804904051039 : Int) * (-44109785371 : Int) * (198787655440796524647242792960000 : Int) = (-115431448877520538548578719550469 : Int) * 1446370555210134805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.hi) - (1 : Rat))) = N3.frac (-115431448877520538548578719550469) (198787655440796524647242792960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (621211423252489139522633728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (159663638121 : Int) * (621211423252489139522633728 : Int) = (566088999412044802501640625 : Int) * 289274111042026961 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.hi) = N3.frac (566088999412044802501640625) (621211423252489139522633728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (621211423252489139522633728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-115431448877520538548578719550469 : Int) * 621211423252489139522633728 + (566088999412044802501640625 : Int) * 198787655440796524647242792960000) * (198787655440796524647242792960000 : Int) = (65717030934333798251946280449531 : Int) * 198787655440796524647242792960000 * 621211423252489139522633728 := rfl
  have hBridge77 : ((q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.hi)) = N3.frac (65717030934333798251946280449531) (198787655440796524647242792960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1590301243526372197177942343680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (363486552997 : Int) * 1590301243526372197177942343680000 ≤ (525736247469784347216715339545209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104858167268784473930583123165184 rfl
  have hInt80 : (525736247469784347216715339545209 : Int) * 1099511627776 < ((363486552997 : Int)+1) * 1590301243526372197177942343680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485443076257587723247359220514815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.lo))) = N3.frac (363486552997) 1099511627776 := root129_rdn_cert (363486552997 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (198787655440796524647242792960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((363486553001 : Int)-1) * 198787655440796524647242792960000 < (65717030934333798251946280449531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88276363724414410049367945773055 rfl
  have hInt84 : (65717030934333798251946280449531 : Int) * 1099511627776 ≤ (363486553001 : Int) * 198787655440796524647242792960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110511291716382114597874847186944 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.hi))) = N3.frac (363486553001) 1099511627776 := root129_rup_cert (363486553001 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P00.g.lo = N3.frac (363486552997) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (363486552997 : Int) * 1099511627776 = (363486552997 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.lo))) = q11EdgeS004G021082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P00.g.hi = N3.frac (363486553001) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (363486553001 : Int) * 1099511627776 = (363486553001 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P00AtanValue.hi))) = q11EdgeS004G021082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P00.l.lo = N3.frac (746633344807) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746633344807 : Int) * 1099511627776 = (746633344807 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.lo) = q11EdgeS004G021082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P00.l.hi = N3.frac (93329168101) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93329168101 : Int) * 137438953472 = (93329168101 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P00LogValue.hi) = q11EdgeS004G021082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P00.a.lo = N3.frac (638654552483) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (638654552483 : Int) * 549755813888 = (638654552483 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G021082P00AtanValue.lo = q11EdgeS004G021082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P00.a.hi = N3.frac (159663638121) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (159663638121 : Int) * 137438953472 = (159663638121 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G021082P00AtanValue.hi = q11EdgeS004G021082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P00_exact : edge (q11EdgeS004G021082X - pinnedEdge 0) q11EdgeS004G021082Y = q11EdgeS004G021082P00 := by
  rw [q11EdgeS004G021082P00U_exact]
  exact q11EdgeS004G021082P00AtU_exact

end Li2Lean.P0.Q11Data
end
