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
def q11EdgeS004G021082P02U : Rat := ((2255319865002370349789 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082P02LogArgument : Rat := ((6373701229196144932557891135528122212344521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082P02AtanArgument : Rat := ((2255319865002370349789 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082P02U_exact : q11EdgeS004G021082X - pinnedEdge 2 = q11EdgeS004G021082P02U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (16 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (2255319865002370349789 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 2) = N3.frac (2255319865002370349789) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P02U = N3.frac (2255319865002370349789) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2255319865002370349789 : Int) * 1446370555210134805000 = (2255319865002370349789 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 2) = q11EdgeS004G021082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P02LogArgument_exact : q11EdgeS004G021082P02U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P02LogArgument := by
  have hBridge1 : q11EdgeS004G021082P02U = N3.frac (2255319865002370349789) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255319865002370349789 : Int) * (2255319865002370349789 : Int) * (2091987782978873614109490186272388025000000 : Int) = (5086467693474310018932266135528122212344521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082P02U * q11EdgeS004G021082P02U) = N3.frac (5086467693474310018932266135528122212344521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02U ^ 2) = (q11EdgeS004G021082P02U * q11EdgeS004G021082P02U) := pow_two q11EdgeS004G021082P02U
  have hBridge8 : (q11EdgeS004G021082P02U ^ 2) = N3.frac (5086467693474310018932266135528122212344521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5086467693474310018932266135528122212344521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (6373701229196144932557891135528122212344521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P02U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (6373701229196144932557891135528122212344521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P02LogArgument = N3.frac (6373701229196144932557891135528122212344521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6373701229196144932557891135528122212344521 : Int) * 2091987782978873614109490186272388025000000 = (6373701229196144932557891135528122212344521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082P02U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P02AtanArgument_exact : q11EdgeS004G021082P02U / q11EdgeS004G021082Y = q11EdgeS004G021082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P02U = N3.frac (2255319865002370349789) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2255319865002370349789 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (2255319865002370349789 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P02U / q11EdgeS004G021082Y) = N3.frac (2255319865002370349789) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P02AtanArgument = N3.frac (2255319865002370349789) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2255319865002370349789 : Int) * 1134563147525000000000 = (2255319865002370349789 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P02U / q11EdgeS004G021082Y) = q11EdgeS004G021082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P02LogK : Int := 2
def q11EdgeS004G021082P02LogDown : Rat := ((837476044373 : Rat) / 1099511627776)
def q11EdgeS004G021082P02LogUp : Rat := ((418738022187 : Rat) / 549755813888)
def q11EdgeS004G021082P02LogY : Rat := ((-262035583403 : Rat) / 1936987672149)
theorem q11EdgeS004G021082P02LogK_exact : logRed q11EdgeS004G021082P02LogArgument = q11EdgeS004G021082P02LogK := by
  have hBridge1 : q11EdgeS004G021082P02LogArgument = N3.frac (6373701229196144932557891135528122212344521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (886151415830186094987244898208214438237881 : Int) * 6373701229196144932557891135528122212344521 + (-2699855331032685798521678927750539977767717 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P02LogArgument.num = (6373701229196144932557891135528122212344521 : Int) ∧ q11EdgeS004G021082P02LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (886151415830186094987244898208214438237881) (-2699855331032685798521678927750539977767717) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6373701229196144932557891135528122212344521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6373701229196144932557891135528122212344521 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6373701229196144932557891135528122212344521 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (6373701229196144932557891135528122212344521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (6373701229196144932557891135528122212344521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P02LogArgument / pow2z (2 : Int)) = N3.frac (6373701229196144932557891135528122212344521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (6373701229196144932557891135528122212344521 : Int) * 3 ≤ (4 : Int) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14350700840073543028078169573773841762966437 rfl
  have hBridge42 : (q11EdgeS004G021082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8367951131915494456437960745089552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8367951131915494456437960745089552099999999 rfl
  have hInt45 : (2 : Int) * 8367951131915494456437960745089552100000000 ≤ (6373701229196144932557891135528122212344521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2385201423757445884797751916405262437033563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6373701229196144932557891135528122212344521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G021082P02LogDown_exact : rdn (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK) = q11EdgeS004G021082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogArgument = N3.frac (6373701229196144932557891135528122212344521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8367951131915494456437960745089552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6373701229196144932557891135528122212344521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (6373701229196144932557891135528122212344521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK) = N3.frac (6373701229196144932557891135528122212344521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8367951131915494456437960745089552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (837476044373 : Int) * 8367951131915494456437960745089552100000000 ≤ (6373701229196144932557891135528122212344521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8189158894667493302076802761291272725015296 rfl
  have hInt18 : (6373701229196144932557891135528122212344521 : Int) * 1099511627776 < ((837476044373 : Int)+1) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178792237248001154361157983798279374984703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK)) = N3.frac (837476044373) 1099511627776 := root129_rdn_cert (837476044373 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P02LogDown = N3.frac (837476044373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (837476044373 : Int) * 1099511627776 = (837476044373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK)) = q11EdgeS004G021082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P02LogUp_exact : rup (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK) = q11EdgeS004G021082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogArgument = N3.frac (6373701229196144932557891135528122212344521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8367951131915494456437960745089552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6373701229196144932557891135528122212344521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (6373701229196144932557891135528122212344521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK) = N3.frac (6373701229196144932557891135528122212344521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8367951131915494456437960745089552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((837476044374 : Int)-1) * 8367951131915494456437960745089552100000000 < (6373701229196144932557891135528122212344521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8189158894667493302076802761291272725015295 rfl
  have hInt18 : (6373701229196144932557891135528122212344521 : Int) * 1099511627776 ≤ (837476044374 : Int) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178792237248001154361157983798279374984704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK)) = N3.frac (837476044374) 1099511627776 := root129_rup_cert (837476044374 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P02LogUp = N3.frac (418738022187) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (837476044374 : Int) * 549755813888 = (418738022187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P02LogArgument / pow2z q11EdgeS004G021082P02LogK)) = q11EdgeS004G021082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P02LogY_exact : logCoordinate q11EdgeS004G021082P02LogDown = q11EdgeS004G021082P02LogY := by
  have hBridge1 : q11EdgeS004G021082P02LogDown = N3.frac (837476044373) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((837476044373 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-262035583403 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P02LogDown - (1 : Rat)) = N3.frac (-262035583403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((837476044373 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1936987672149 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P02LogDown + (1 : Rat)) = N3.frac (1936987672149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-262035583403 : Int) * 1099511627776 * (1936987672149 : Int) = (-262035583403 : Int) * 1099511627776 * (1936987672149 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P02LogDown - (1 : Rat)) / (q11EdgeS004G021082P02LogDown + (1 : Rat))) = N3.frac (-262035583403) (1936987672149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P02LogDown = ((q11EdgeS004G021082P02LogDown - (1 : Rat)) / (q11EdgeS004G021082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P02LogDown = N3.frac (-262035583403) (1936987672149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt23 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-262035583403 : Int) * 1936987672149 = (-262035583403 : Int) * 1936987672149 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P02LogDown = q11EdgeS004G021082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P02LogH0 : Rat := ((26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532 : Rat) / 26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035)
def q11EdgeS004G021082P02LogH1 : Rat := ((2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033 : Rat) / 6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035)
def q11EdgeS004G021082P02LogH2 : Rat := ((374610892276285674534953109423398725958973651845309975745565575159805222432 : Rat) / 1848541412621892282099414221980606441197885847647213591882225479798959411035)
def q11EdgeS004G021082P02LogH3 : Rat := ((14280281836776932514242326187403706142973991974005 : Rat) / 98538391046200396819603550870015315500436510574807)
def q11EdgeS004G021082P02LogH4 : Rat := ((423122196821751274086908 : Rat) / 3751921242057201910278201)
def q11EdgeS004G021082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P02LogP1 : Rat := ((68662646969350569060409 : Rat) / 3751921242057201910278201)
def q11EdgeS004G021082P02LogP2 : Rat := ((4714559088837666886227357302166758049091247281 : Rat) / 14076913006600056688514792981430759357205215796401)
def q11EdgeS004G021082P02LogP3 : Rat := ((323714106333003808508667054748732824044163208792287697744606045997929 : Rat) / 52815468932054065202840406342303041177082452789920388339492156565684554601)
def q11EdgeS004G021082P02LogP4 : Rat := ((22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961 : Rat) / 198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801)
def q11EdgeS004G021082P02LogP5 : Rat := ((1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049 : Rat) / 743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001)
def q11EdgeS004G021082P02LogP6 : Rat := ((104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041 : Rat) / 2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201)
theorem q11EdgeS004G021082P02LogH6_exact : hsum (q11EdgeS004G021082P02LogY ^ 2) 6 0 = q11EdgeS004G021082P02LogH6 := by
  have hBridge1 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt2 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge6 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge8 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P02LogH5_exact : hsum (q11EdgeS004G021082P02LogY ^ 2) 5 1 = q11EdgeS004G021082P02LogH5 := by
  have hBridge1 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt2 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge6 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge8 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68662646969350569060409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3751921242057201910278201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH6)) = q11EdgeS004G021082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 5 0 q11EdgeS004G021082P02LogH6 q11EdgeS004G021082P02LogH5 q11EdgeS004G021082P02LogH6_exact hBridge32
theorem q11EdgeS004G021082P02LogH4_exact : hsum (q11EdgeS004G021082P02LogY ^ 2) 4 2 = q11EdgeS004G021082P02LogH4 := by
  have hBridge1 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt2 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge6 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge8 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogH4 = N3.frac (423122196821751274086908) (3751921242057201910278201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68662646969350569060409 : Int) * (1 : Int) * (3751921242057201910278201 : Int) = (6242058815395506278219 : Int) * 3751921242057201910278201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH5) = N3.frac (6242058815395506278219) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3751921242057201910278201 + (6242058815395506278219 : Int) * 9) * (3751921242057201910278201 : Int) = (423122196821751274086908 : Int) * 9 * 3751921242057201910278201 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH5)) = N3.frac (423122196821751274086908) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423122196821751274086908 : Int) * 3751921242057201910278201 = (423122196821751274086908 : Int) * 3751921242057201910278201 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH5)) = q11EdgeS004G021082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 4 1 q11EdgeS004G021082P02LogH5 q11EdgeS004G021082P02LogH4 q11EdgeS004G021082P02LogH5_exact hBridge32
theorem q11EdgeS004G021082P02LogH3_exact : hsum (q11EdgeS004G021082P02LogY ^ 2) 3 3 = q11EdgeS004G021082P02LogH3 := by
  have hBridge1 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt2 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge6 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge8 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogH3 = N3.frac (14280281836776932514242326187403706142973991974005) (98538391046200396819603550870015315500436510574807) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P02LogH4 = N3.frac (423122196821751274086908) (3751921242057201910278201) := rfl
  have hInt19 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14076913006600056688514792981430759357205215796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68662646969350569060409 : Int) * (423122196821751274086908 : Int) * (14076913006600056688514792981430759357205215796401 : Int) = (29052690025267975103933315138992397966968025372 : Int) * 3751921242057201910278201 * 3751921242057201910278201 := rfl
  have hBridge23 : ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH4) = N3.frac (29052690025267975103933315138992397966968025372) (14076913006600056688514792981430759357205215796401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14076913006600056688514792981430759357205215796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98538391046200396819603550870015315500436510574807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14076913006600056688514792981430759357205215796401 + (29052690025267975103933315138992397966968025372 : Int) * 7) * (98538391046200396819603550870015315500436510574807 : Int) = (14280281836776932514242326187403706142973991974005 : Int) * 7 * 14076913006600056688514792981430759357205215796401 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH4)) = N3.frac (14280281836776932514242326187403706142973991974005) (98538391046200396819603550870015315500436510574807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98538391046200396819603550870015315500436510574807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98538391046200396819603550870015315500436510574807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14280281836776932514242326187403706142973991974005 : Int) * 98538391046200396819603550870015315500436510574807 = (14280281836776932514242326187403706142973991974005 : Int) * 98538391046200396819603550870015315500436510574807 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH4)) = q11EdgeS004G021082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 3 2 q11EdgeS004G021082P02LogH4 q11EdgeS004G021082P02LogH3 q11EdgeS004G021082P02LogH4_exact hBridge32
theorem q11EdgeS004G021082P02LogH2_exact : hsum (q11EdgeS004G021082P02LogY ^ 2) 2 4 = q11EdgeS004G021082P02LogH2 := by
  have hBridge1 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt2 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge6 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge8 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogH2 = N3.frac (374610892276285674534953109423398725958973651845309975745565575159805222432) (1848541412621892282099414221980606441197885847647213591882225479798959411035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P02LogH3 = N3.frac (14280281836776932514242326187403706142973991974005) (98538391046200396819603550870015315500436510574807) := rfl
  have hInt19 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98538391046200396819603550870015315500436510574807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (369708282524378456419882844396121288239577169529442718376445095959791882207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68662646969350569060409 : Int) * (14280281836776932514242326187403706142973991974005 : Int) * (369708282524378456419882844396121288239577169529442718376445095959791882207 : Int) = (980521950381443623014053005455487543879296463173451473824095840002668045 : Int) * 3751921242057201910278201 * 98538391046200396819603550870015315500436510574807 := rfl
  have hBridge23 : ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH3) = N3.frac (980521950381443623014053005455487543879296463173451473824095840002668045) (369708282524378456419882844396121288239577169529442718376445095959791882207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (369708282524378456419882844396121288239577169529442718376445095959791882207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1848541412621892282099414221980606441197885847647213591882225479798959411035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 369708282524378456419882844396121288239577169529442718376445095959791882207 + (980521950381443623014053005455487543879296463173451473824095840002668045 : Int) * 5) * (1848541412621892282099414221980606441197885847647213591882225479798959411035 : Int) = (374610892276285674534953109423398725958973651845309975745565575159805222432 : Int) * 5 * 369708282524378456419882844396121288239577169529442718376445095959791882207 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH3)) = N3.frac (374610892276285674534953109423398725958973651845309975745565575159805222432) (1848541412621892282099414221980606441197885847647213591882225479798959411035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1848541412621892282099414221980606441197885847647213591882225479798959411035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1848541412621892282099414221980606441197885847647213591882225479798959411035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (374610892276285674534953109423398725958973651845309975745565575159805222432 : Int) * 1848541412621892282099414221980606441197885847647213591882225479798959411035 = (374610892276285674534953109423398725958973651845309975745565575159805222432 : Int) * 1848541412621892282099414221980606441197885847647213591882225479798959411035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH3)) = q11EdgeS004G021082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 2 3 q11EdgeS004G021082P02LogH3 q11EdgeS004G021082P02LogH2 q11EdgeS004G021082P02LogH3_exact hBridge32
theorem q11EdgeS004G021082P02LogH1_exact : hsum (q11EdgeS004G021082P02LogY ^ 2) 1 5 = q11EdgeS004G021082P02LogH1 := by
  have hBridge1 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt2 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge6 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge8 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogH1 = N3.frac (2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033) (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P02LogH2 = N3.frac (374610892276285674534953109423398725958973651845309975745565575159805222432) (1848541412621892282099414221980606441197885847647213591882225479798959411035) := rfl
  have hInt19 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1848541412621892282099414221980606441197885847647213591882225479798959411035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68662646969350569060409 : Int) * (374610892276285674534953109423398725958973651845309975745565575159805222432 : Int) * (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) = (25721775447240019069709793187461839158244817689346039333601119461647619249583004195459437489894688 : Int) * 3751921242057201910278201 * 1848541412621892282099414221980606441197885847647213591882225479798959411035 := rfl
  have hBridge23 : ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH2) = N3.frac (25721775447240019069709793187461839158244817689346039333601119461647619249583004195459437489894688) (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 + (25721775447240019069709793187461839158244817689346039333601119461647619249583004195459437489894688 : Int) * 3) * (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) = (2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033 : Int) * 3 * 6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH2)) = N3.frac (2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033) (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033 : Int) * 6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 = (2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033 : Int) * 6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH2)) = q11EdgeS004G021082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 1 4 q11EdgeS004G021082P02LogH2 q11EdgeS004G021082P02LogH1 q11EdgeS004G021082P02LogH2_exact hBridge32
theorem q11EdgeS004G021082P02LogH0_exact : hsum (q11EdgeS004G021082P02LogY ^ 2) 0 6 = q11EdgeS004G021082P02LogH0 := by
  have hBridge1 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt2 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge6 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge8 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P02LogH0 = N3.frac (26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532) (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P02LogH1 = N3.frac (2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033) (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035) := rfl
  have hInt19 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68662646969350569060409 : Int) * (2337582373060074908228038123550498164799300032570280988829975520870408940825722874361868565476344033 : Int) * (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) = (160504593243200663708509165999509720561779250471380974667643888057948020645183830708773789015163930677125280600165243689497 : Int) * 3751921242057201910278201 * 6935581792838504667474984991089108976923165644642804848489123204226283964728419610499227383959348035 := rfl
  have hBridge23 : ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH1) = N3.frac (160504593243200663708509165999509720561779250471380974667643888057948020645183830708773789015163930677125280600165243689497) (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 + (160504593243200663708509165999509720561779250471380974667643888057948020645183830708773789015163930677125280600165243689497 : Int) * 1) * (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) = (26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532 : Int) * 1 * 26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH1)) = N3.frac (26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532) (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532 : Int) * 26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 = (26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532 : Int) * 26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P02LogY ^ 2) * q11EdgeS004G021082P02LogH1)) = q11EdgeS004G021082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 0 5 q11EdgeS004G021082P02LogH1 q11EdgeS004G021082P02LogH0 q11EdgeS004G021082P02LogH1_exact hBridge32
theorem q11EdgeS004G021082P02LogP0_exact : (q11EdgeS004G021082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P02LogP0 := by
  have hBridge1 : q11EdgeS004G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P02LogP1_exact : (q11EdgeS004G021082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P02LogP1 := by
  have hBridge1 : q11EdgeS004G021082P02LogP1 = N3.frac (68662646969350569060409) (3751921242057201910278201) := rfl
  have hBridge2 : q11EdgeS004G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt4 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge8 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge10 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (68662646969350569060409 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1 * 3751921242057201910278201 := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogP0 * (q11EdgeS004G021082P02LogY ^ 2)) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68662646969350569060409 : Int) * 3751921242057201910278201 = (68662646969350569060409 : Int) * 3751921242057201910278201 := rfl
  have hBridge19 : (q11EdgeS004G021082P02LogP0 * (q11EdgeS004G021082P02LogY ^ 2)) = q11EdgeS004G021082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 0 q11EdgeS004G021082P02LogP0 q11EdgeS004G021082P02LogP1 q11EdgeS004G021082P02LogP0_exact hBridge19
theorem q11EdgeS004G021082P02LogP2_exact : (q11EdgeS004G021082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P02LogP2 := by
  have hBridge1 : q11EdgeS004G021082P02LogP2 = N3.frac (4714559088837666886227357302166758049091247281) (14076913006600056688514792981430759357205215796401) := rfl
  have hBridge2 : q11EdgeS004G021082P02LogP1 = N3.frac (68662646969350569060409) (3751921242057201910278201) := rfl
  have hBridge3 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt4 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge8 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge10 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge9.trans hBridge8
  have hInt11 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14076913006600056688514792981430759357205215796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68662646969350569060409 : Int) * (68662646969350569060409 : Int) * (14076913006600056688514792981430759357205215796401 : Int) = (4714559088837666886227357302166758049091247281 : Int) * 3751921242057201910278201 * 3751921242057201910278201 := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogP1 * (q11EdgeS004G021082P02LogY ^ 2)) = N3.frac (4714559088837666886227357302166758049091247281) (14076913006600056688514792981430759357205215796401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14076913006600056688514792981430759357205215796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14076913006600056688514792981430759357205215796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4714559088837666886227357302166758049091247281 : Int) * 14076913006600056688514792981430759357205215796401 = (4714559088837666886227357302166758049091247281 : Int) * 14076913006600056688514792981430759357205215796401 := rfl
  have hBridge19 : (q11EdgeS004G021082P02LogP1 * (q11EdgeS004G021082P02LogY ^ 2)) = q11EdgeS004G021082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 1 q11EdgeS004G021082P02LogP1 q11EdgeS004G021082P02LogP2 q11EdgeS004G021082P02LogP1_exact hBridge19
theorem q11EdgeS004G021082P02LogP3_exact : (q11EdgeS004G021082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P02LogP3 := by
  have hBridge1 : q11EdgeS004G021082P02LogP3 = N3.frac (323714106333003808508667054748732824044163208792287697744606045997929) (52815468932054065202840406342303041177082452789920388339492156565684554601) := rfl
  have hBridge2 : q11EdgeS004G021082P02LogP2 = N3.frac (4714559088837666886227357302166758049091247281) (14076913006600056688514792981430759357205215796401) := rfl
  have hBridge3 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt4 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge8 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge10 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge9.trans hBridge8
  have hInt11 : (14076913006600056688514792981430759357205215796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52815468932054065202840406342303041177082452789920388339492156565684554601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4714559088837666886227357302166758049091247281 : Int) * (68662646969350569060409 : Int) * (52815468932054065202840406342303041177082452789920388339492156565684554601 : Int) = (323714106333003808508667054748732824044163208792287697744606045997929 : Int) * 14076913006600056688514792981430759357205215796401 * 3751921242057201910278201 := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogP2 * (q11EdgeS004G021082P02LogY ^ 2)) = N3.frac (323714106333003808508667054748732824044163208792287697744606045997929) (52815468932054065202840406342303041177082452789920388339492156565684554601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52815468932054065202840406342303041177082452789920388339492156565684554601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52815468932054065202840406342303041177082452789920388339492156565684554601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (323714106333003808508667054748732824044163208792287697744606045997929 : Int) * 52815468932054065202840406342303041177082452789920388339492156565684554601 = (323714106333003808508667054748732824044163208792287697744606045997929 : Int) * 52815468932054065202840406342303041177082452789920388339492156565684554601 := rfl
  have hBridge19 : (q11EdgeS004G021082P02LogP2 * (q11EdgeS004G021082P02LogY ^ 2)) = q11EdgeS004G021082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 2 q11EdgeS004G021082P02LogP2 q11EdgeS004G021082P02LogP3 q11EdgeS004G021082P02LogP2_exact hBridge19
theorem q11EdgeS004G021082P02LogP4_exact : (q11EdgeS004G021082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P02LogP4 := by
  have hBridge1 : q11EdgeS004G021082P02LogP4 = N3.frac (22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961) (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801) := rfl
  have hBridge2 : q11EdgeS004G021082P02LogP3 = N3.frac (323714106333003808508667054748732824044163208792287697744606045997929) (52815468932054065202840406342303041177082452789920388339492156565684554601) := rfl
  have hBridge3 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt4 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge8 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge10 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge9.trans hBridge8
  have hInt11 : (52815468932054065202840406342303041177082452789920388339492156565684554601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (323714106333003808508667054748732824044163208792287697744606045997929 : Int) * (68662646969350569060409 : Int) * (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 : Int) = (22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961 : Int) * 52815468932054065202840406342303041177082452789920388339492156565684554601 * 3751921242057201910278201 := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogP3 * (q11EdgeS004G021082P02LogY ^ 2)) = N3.frac (22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961) (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961 : Int) * 198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 = (22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961 : Int) * 198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 := rfl
  have hBridge19 : (q11EdgeS004G021082P02LogP3 * (q11EdgeS004G021082P02LogY ^ 2)) = q11EdgeS004G021082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 3 q11EdgeS004G021082P02LogP3 q11EdgeS004G021082P02LogP4 q11EdgeS004G021082P02LogP3_exact hBridge19
theorem q11EdgeS004G021082P02LogP5_exact : (q11EdgeS004G021082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P02LogP5 := by
  have hBridge1 : q11EdgeS004G021082P02LogP5 = N3.frac (1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049) (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001) := rfl
  have hBridge2 : q11EdgeS004G021082P02LogP4 = N3.frac (22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961) (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801) := rfl
  have hBridge3 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt4 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge8 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge10 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge9.trans hBridge8
  have hInt11 : (198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22227067402141851807061384618588738866363049898031626459746621246182710562120555604289892961 : Int) * (68662646969350569060409 : Int) * (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 : Int) = (1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049 : Int) * 198159479795385847642142428316831685054947589846937281385403520120750970420811988871406496684552801 * 3751921242057201910278201 := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogP4 * (q11EdgeS004G021082P02LogY ^ 2)) = N3.frac (1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049) (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049 : Int) * 743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 = (1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049 : Int) * 743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 := rfl
  have hBridge19 : (q11EdgeS004G021082P02LogP4 * (q11EdgeS004G021082P02LogY ^ 2)) = q11EdgeS004G021082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 4 q11EdgeS004G021082P02LogP4 q11EdgeS004G021082P02LogP5 q11EdgeS004G021082P02LogP4_exact hBridge19
theorem q11EdgeS004G021082P02LogP6_exact : (q11EdgeS004G021082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P02LogP6 := by
  have hBridge1 : q11EdgeS004G021082P02LogP6 = N3.frac (104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041) (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201) := rfl
  have hBridge2 : q11EdgeS004G021082P02LogP5 = N3.frac (1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049) (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001) := rfl
  have hBridge3 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hInt4 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge8 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge10 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge9.trans hBridge8
  have hInt11 : (743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1526169282197226047222986934920622120137140583154646169820290074363757730268877922995194785720722032193992952881049 : Int) * (68662646969350569060409 : Int) * (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 : Int) = (104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041 : Int) * 743478761559313076138760436302038786887964322777259863374739550471080297004289210778434631563959739455278088497189183791001 * 3751921242057201910278201 := rfl
  have hBridge15 : (q11EdgeS004G021082P02LogP5 * (q11EdgeS004G021082P02LogY ^ 2)) = N3.frac (104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041) (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041 : Int) * 2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 = (104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041 : Int) * 2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 := rfl
  have hBridge19 : (q11EdgeS004G021082P02LogP5 * (q11EdgeS004G021082P02LogY ^ 2)) = q11EdgeS004G021082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02LogY ^ 2) 5 q11EdgeS004G021082P02LogP5 q11EdgeS004G021082P02LogP6 q11EdgeS004G021082P02LogP5_exact hBridge19
def q11EdgeS004G021082P02LogPositive : QI := ⟨((153116015003 : Rat) / 137438953472), ((1224928120049 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P02LogPositive_exact : logPos q11EdgeS004G021082P02LogArgument q11EdgeS004G021082P02LogK = q11EdgeS004G021082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P02LogArgument q11EdgeS004G021082P02LogK q11EdgeS004G021082P02LogDown q11EdgeS004G021082P02LogUp q11EdgeS004G021082P02LogY q11EdgeS004G021082P02LogH0 q11EdgeS004G021082P02LogP6 q11EdgeS004G021082P02LogPositive
    q11EdgeS004G021082P02LogDown_exact q11EdgeS004G021082P02LogUp_exact q11EdgeS004G021082P02LogY_exact q11EdgeS004G021082P02LogH0_exact q11EdgeS004G021082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P02LogDown = N3.frac (837476044373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P02LogUp = N3.frac (418738022187) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082P02LogY = N3.frac (-262035583403) (1936987672149) := rfl
  have hBridge7 : q11EdgeS004G021082P02LogH0 = N3.frac (26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532) (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035) := rfl
  have hBridge8 : q11EdgeS004G021082P02LogP6 = N3.frac (104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041) (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (837476044373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837476044372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1936987672149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1936987672148 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-262035583403 : Int) * 1 < (0 : Int) * 1936987672149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262035583402 rfl
  have hBridge16 : q11EdgeS004G021082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082P02LogY) = N3.frac (262035583403) (1936987672149) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-262035583403) (1936987672149))
  have hInt18 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-262035583403 : Int) * (26182261247819158328565124436570867261640530547675476192783528154545758415795306207953985893753754811611858378001786676374532 : Int) * (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 : Int) = (-6860684100882051914065988741616138871657649464930586509691869098465073752942020112430250332648997515682531668872711473120152849551092396 : Int) * 1936987672149 * 26021756654575957664856615270571357541078751297204095218115884266487810395150122377245212104738590880934733097401621432685035 := rfl
  have hBridge22 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0) = N3.frac (-6860684100882051914065988741616138871657649464930586509691869098465073752942020112430250332648997515682531668872711473120152849551092396) (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6860684100882051914065988741616138871657649464930586509691869098465073752942020112430250332648997515682531668872711473120152849551092396 : Int) * (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 : Int) = (-13721368201764103828131977483232277743315298929861173019383738196930147505884040224860500665297995031365063337745422946240305699102184792 : Int) * 1 * 50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) = N3.frac (-13721368201764103828131977483232277743315298929861173019383738196930147505884040224860500665297995031365063337745422946240305699102184792) (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5403176282022368606765512182571509347371881863151551323903548325346821383713816350368977136668096154753007076815065438324190424924585132183693508318649080182949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262035583403 : Int) * (104790822638975296442848234240555198266310395053924477182939066190110204065450221560359897647730688015368440258852632095695957757472289041 : Int) * (5403176282022368606765512182571509347371881863151551323903548325346821383713816350368977136668096154753007076815065438324190424924585132183693508318649080182949 : Int) = (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523 : Int) * 1936987672149 * 2789473758512768178705842441698482231516653664409883723775437456942307892308264765463641880429073538558419446445429385677484810785434826131750269201 := rfl
  have hBridge32 : ((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) = N3.frac (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523) (5403176282022368606765512182571509347371881863151551323903548325346821383713816350368977136668096154753007076815065438324190424924585132183693508318649080182949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1936987672149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-262035583403 : Int) * (-262035583403 : Int) * (3751921242057201910278201 : Int) = (68662646969350569060409 : Int) * 1936987672149 * 1936987672149 := rfl
  have hBridge37 : (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) = N3.frac (68662646969350569060409) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082P02LogY ^ 2) = (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogY) := pow_two q11EdgeS004G021082P02LogY
  have hBridge39 : (q11EdgeS004G021082P02LogY ^ 2) = N3.frac (68662646969350569060409) (3751921242057201910278201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3751921242057201910278201 - (68662646969350569060409 : Int) * 1) * (3751921242057201910278201 : Int) = (3683258595087851341217792 : Int) * 1 * 3751921242057201910278201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2)) = N3.frac (3683258595087851341217792) (3751921242057201910278201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5403176282022368606765512182571509347371881863151551323903548325346821383713816350368977136668096154753007076815065438324190424924585132183693508318649080182949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3751921242057201910278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5304294572724480887197935876612371822203254534876291785334277378312500583397982298877461579977592469212687026329696101266392082206047873501128371110684297003008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3683258595087851341217792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523 : Int) * 3751921242057201910278201 * (5304294572724480887197935876612371822203254534876291785334277378312500583397982298877461579977592469212687026329696101266392082206047873501128371110684297003008 : Int) = (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523 : Int) * 5403176282022368606765512182571509347371881863151551323903548325346821383713816350368977136668096154753007076815065438324190424924585132183693508318649080182949 * (3683258595087851341217792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))) = N3.frac (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523) (5304294572724480887197935876612371822203254534876291785334277378312500583397982298877461579977592469212687026329696101266392082206047873501128371110684297003008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5304294572724480887197935876612371822203254534876291785334277378312500583397982298877461579977592469212687026329696101266392082206047873501128371110684297003008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523 : Int) * (2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 : Int) = (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523 : Int) * 1 * 5304294572724480887197935876612371822203254534876291785334277378312500583397982298877461579977592469212687026329696101266392082206047873501128371110684297003008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2)))) = N3.frac (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523) (2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G021082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((418738022187 : Int) * 1099511627776 - (837476044373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G021082P02LogUp - q11EdgeS004G021082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (837476044373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (837476044373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (837476044373 : Int) = (1 : Int) * 1099511627776 * (837476044373 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082P02LogUp - q11EdgeS004G021082P02LogDown) / q11EdgeS004G021082P02LogDown) = N3.frac (1) (837476044373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (92825155022678415525963877840716506888556954360335106243349854120468760209464690230355577649607868211222022960769681772161861438605837786269746494436975197552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13721368201764103828131977483232277743315298929861173019383738196930147505884040224860500665297995031365063337745422946240305699102184792 : Int) * 2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 - (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523 : Int) * 50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215) * (92825155022678415525963877840716506888556954360335106243349854120468760209464690230355577649607868211222022960769681772161861438605837786269746494436975197552640 : Int) = (-25269673683717447445745770799645226683374209287045941604240122658412148707904426035414727472742603939343548392701455630208671111800542866888045983864184294637937 : Int) * 50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 * 2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) = N3.frac (-25269673683717447445745770799645226683374209287045941604240122658412148707904426035414727472742603939343548392701455630208671111800542866888045983864184294637937) (92825155022678415525963877840716506888556954360335106243349854120468760209464690230355577649607868211222022960769681772161861438605837786269746494436975197552640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (92825155022678415525963877840716506888556954360335106243349854120468760209464690230355577649607868211222022960769681772161861438605837786269746494436975197552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8852496626155702164265048774787569702964492260011206268630013858839870472856968901668126835785662480470850273205726792541681426868995455386137628024766464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25269673683717447445745770799645226683374209287045941604240122658412148707904426035414727472742603939343548392701455630208671111800542866888045983864184294637937 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 92825155022678415525963877840716506888556954360335106243349854120468760209464690230355577649607868211222022960769681772161861438605837786269746494436975197552640) * (8852496626155702164265048774787569702964492260011206268630013858839870472856968901668126835785662480470850273205726792541681426868995455386137628024766464000000000000000000000 : Int) = (9862262277059682120642061298581631271791823736462487734104780613908449101906230669709823419894777473390553044710636461872085402718716918924926967303677828530931465865014592351 : Int) * 92825155022678415525963877840716506888556954360335106243349854120468760209464690230355577649607868211222022960769681772161861438605837786269746494436975197552640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) + ((q11EdgeS004G021082P02LogK : Rat) * L2.lo)) = N3.frac (9862262277059682120642061298581631271791823736462487734104780613908449101906230669709823419894777473390553044710636461872085402718716918924926967303677828530931465865014592351) (8852496626155702164265048774787569702964492260011206268630013858839870472856968901668126835785662480470850273205726792541681426868995455386137628024766464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13721368201764103828131977483232277743315298929861173019383738196930147505884040224860500665297995031365063337745422946240305699102184792 : Int) * 2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 + (27458924345484191849506607706212282020336978528238506023333200167325559831153631202424514758768478213133649473222601786597812816288094841464278386523 : Int) * 50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215) * (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 : Int) = (-8423224560598440913853959123393254714646449848540784369087809078926274898730545615744657762857629302076584972594033389027696328912898656582626448320561602527109 : Int) * 50403821847574834125952989118807299628688907117459074448688029079064918229385919382892677402113359922628247887536591179434732247358590215 * 2652147286362240443598967938306185911101627267438145892667138689156250291698991149438730789988796234606343513164848050633196041103023936750564185555342148501504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) = N3.frac (-8423224560598440913853959123393254714646449848540784369087809078926274898730545615744657762857629302076584972594033389027696328912898656582626448320561602527109) (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (837476044373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8423224560598440913853959123393254714646449848540784369087809078926274898730545615744657762857629302076584972594033389027696328912898656582626448320561602527109 : Int) * 837476044373 + (1 : Int) * 30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880) * (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 : Int) = (-8423224560561494521716786778308054871130934761960510568652187812942182002303660355447078797539243543984645965080029691527066868412590305816730473518114138652549 : Int) * 30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 * 837476044373 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) + ((q11EdgeS004G021082P02LogUp - q11EdgeS004G021082P02LogDown) / q11EdgeS004G021082P02LogDown)) = N3.frac (-8423224560561494521716786778308054871130934761960510568652187812942182002303660355447078797539243543984645965080029691527066868412590305816730473518114138652549) (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2950832208718567388088349591595856567654830753337068756210004619613290157618989633889375611928554160156950091068575597513893808956331818462045876008255488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8423224560561494521716786778308054871130934761960510568652187812942182002303660355447078797539243543984645965080029691527066868412590305816730473518114138652549 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880) * (2950832208718567388088349591595856567654830753337068756210004619613290157618989633889375611928554160156950091068575597513893808956331818462045876008255488000000000000000000000 : Int) = (3287420759084520221523436274750447108762651011775167411003978013941540151223641140763947379555373653641702243387399853976241836067712288944512064706842625349341374095204968843 : Int) * 30941718340892805175321292613572168962852318120111702081116618040156253403154896743451859216535956070407340986923227257387287146201945928756582164812325065850880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) + ((q11EdgeS004G021082P02LogUp - q11EdgeS004G021082P02LogDown) / q11EdgeS004G021082P02LogDown)) + ((q11EdgeS004G021082P02LogK : Rat) * L2.hi)) = N3.frac (3287420759084520221523436274750447108762651011775167411003978013941540151223641140763947379555373653641702243387399853976241836067712288944512064706842625349341374095204968843) (2950832208718567388088349591595856567654830753337068756210004619613290157618989633889375611928554160156950091068575597513893808956331818462045876008255488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8852496626155702164265048774787569702964492260011206268630013858839870472856968901668126835785662480470850273205726792541681426868995455386137628024766464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1224928120024 : Int) * 8852496626155702164265048774787569702964492260011206268630013858839870472856968901668126835785662480470850273205726792541681426868995455386137628024766464000000000000000000000 ≤ (9862262277059682120642061298581631271791823736462487734104780613908449101906230669709823419894777473390553044710636461872085402718716918924926967303677828530931465865014592351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8024393187422199304259433445097585004318444682534400812059205504210151201811843465518613192392264479987103315304686564388491689756540075082137700363395662739974325841088741376 rfl
  have hInt115 : (9862262277059682120642061298581631271791823736462487734104780613908449101906230669709823419894777473390553044710636461872085402718716918924926967303677828530931465865014592351 : Int) * 1099511627776 < ((1224928120024 : Int)+1) * 8852496626155702164265048774787569702964492260011206268630013858839870472856968901668126835785662480470850273205726792541681426868995455386137628024766464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828103438733502860005615329689984698646047577476805456570808354629719271045125436149513643393398000483746957901040228153189737112455380303999927661370801260025674158911258623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) + ((q11EdgeS004G021082P02LogK : Rat) * L2.lo))) = N3.frac (1224928120024) 1099511627776 := root129_rdn_cert (1224928120024 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2950832208718567388088349591595856567654830753337068756210004619613290157618989633889375611928554160156950091068575597513893808956331818462045876008255488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1224928120049 : Int)-1) * 2950832208718567388088349591595856567654830753337068756210004619613290157618989633889375611928554160156950091068575597513893808956331818462045876008255488000000000000000000000 < (3287420759084520221523436274750447108762651011775167411003978013941540151223641140763947379555373653641702243387399853976241836067712288944512064706842625349341374095204968843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2912062528357835219348503135729568339136429392652896327875571848196292789736672749955137951690084228398243501740121240655686459020235669167473799396831456923374488930293383167 rfl
  have hInt119 : (3287420759084520221523436274750447108762651011775167411003978013941540151223641140763947379555373653641702243387399853976241836067712288944512064706842625349341374095204968843 : Int) * 1099511627776 ≤ (1224928120049 : Int) * 2950832208718567388088349591595856567654830753337068756210004619613290157618989633889375611928554160156950091068575597513893808956331818462045876008255488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38769680360732168739846455866288228518401360684172428334432771416997367882316883934237660238469931758706589328454356858207349936096149294572076611424031076625511069706616832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) + ((q11EdgeS004G021082P02LogUp - q11EdgeS004G021082P02LogDown) / q11EdgeS004G021082P02LogDown)) + ((q11EdgeS004G021082P02LogK : Rat) * L2.hi))) = N3.frac (1224928120049) 1099511627776 := root129_rup_cert (1224928120049 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082P02LogPositive.lo = N3.frac (153116015003) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G021082P02LogPositive.hi = N3.frac (1224928120049) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1224928120024 : Int) * 137438953472 = (153116015003 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) + ((q11EdgeS004G021082P02LogK : Rat) * L2.lo))) = q11EdgeS004G021082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1224928120049 : Int) * 1099511627776 = (1224928120049 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082P02LogY * q11EdgeS004G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P02LogY) * q11EdgeS004G021082P02LogP6) / ((1 : Rat) - (q11EdgeS004G021082P02LogY ^ 2))))) + ((q11EdgeS004G021082P02LogUp - q11EdgeS004G021082P02LogDown) / q11EdgeS004G021082P02LogDown)) + ((q11EdgeS004G021082P02LogK : Rat) * L2.hi))) = q11EdgeS004G021082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082P02LogValue : QI := ⟨((153116015003 : Rat) / 137438953472), ((1224928120049 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P02LogValue_exact : logI q11EdgeS004G021082P02LogArgument = q11EdgeS004G021082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P02LogArgument q11EdgeS004G021082P02LogK q11EdgeS004G021082P02LogPositive q11EdgeS004G021082P02LogValue q11EdgeS004G021082P02LogK_exact q11EdgeS004G021082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P02LogArgument = N3.frac (6373701229196144932557891135528122212344521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (6373701229196144932557891135528122212344521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6373701229196144932557891135528122212344520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P02LogPositive.lo = N3.frac (153116015003) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G021082P02LogPositive.hi = N3.frac (1224928120049) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082P02LogValue.lo = N3.frac (153116015003) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G021082P02LogValue.hi = N3.frac (1224928120049) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (153116015003 : Int) * 137438953472 = (153116015003 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G021082P02LogPositive.lo = q11EdgeS004G021082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1224928120049 : Int) * 1099511627776 = (1224928120049 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082P02LogPositive.hi = q11EdgeS004G021082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P02AtanMagnitude : Rat := ((2255319865002370349789 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082P02AtanReduced : Rat := ((1134563147525000000000 : Rat) / 2255319865002370349789)
def q11EdgeS004G021082P02AtanRatio : Rat := ((13806430047629650211 : Rat) / 5645202877529740699578)
def q11EdgeS004G021082P02AtanDown : Rat := ((2689067285 : Rat) / 1099511627776)
def q11EdgeS004G021082P02AtanUp : Rat := ((1344533643 : Rat) / 549755813888)
def q11EdgeS004G021082P02AtanIndex : Nat := 2
theorem q11EdgeS004G021082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P02AtanArgument = q11EdgeS004G021082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P02AtanArgument = N3.frac (2255319865002370349789) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (2255319865002370349789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2255319865002370349789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P02AtanMagnitude = N3.frac (2255319865002370349789) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2255319865002370349789 : Int) * 1134563147525000000000 = (2255319865002370349789 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082P02AtanArgument = q11EdgeS004G021082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P02AtanMagnitude = q11EdgeS004G021082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P02AtanMagnitude = N3.frac (2255319865002370349789) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (2255319865002370349789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120756717477370349788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (2255319865002370349789 : Int) = (1134563147525000000000 : Int) * 1 * (2255319865002370349789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P02AtanMagnitude) = N3.frac (1134563147525000000000) (2255319865002370349789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P02AtanReduced = N3.frac (1134563147525000000000) (2255319865002370349789) := rfl
  have hInt14 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 2255319865002370349789 = (1134563147525000000000 : Int) * 2255319865002370349789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P02AtanMagnitude) = q11EdgeS004G021082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P02AtanIndex_exact : atIdx q11EdgeS004G021082P02AtanReduced = q11EdgeS004G021082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P02AtanReduced = N3.frac (1134563147525000000000) (2255319865002370349789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2255319865002370349789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255319865002370349788 rfl
  have hInt12 : (1 : Int) * 2255319865002370349789 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6821185315197629650211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2255319865002370349789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255319865002370349788 rfl
  have hInt24 : (3 : Int) * 2255319865002370349789 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2310545585192888950633 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2255319865002370349789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255319865002370349788 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1134563147525000000000 : Int) * 8 < (5 : Int) * 2255319865002370349789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2200094144811851748944 rfl
  have hBridge37 : q11EdgeS004G021082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G021082P02AtanIndex]
theorem q11EdgeS004G021082P02AtanRatio_exact : (q11EdgeS004G021082P02AtanReduced - (q11EdgeS004G021082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P02AtanReduced * ((q11EdgeS004G021082P02AtanIndex : Rat) / 4)) = q11EdgeS004G021082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P02AtanReduced = N3.frac (1134563147525000000000) (2255319865002370349789) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G021082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4510639730004740699578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 2 - (1 : Int) * 2255319865002370349789) * (4510639730004740699578 : Int) = (13806430047629650211 : Int) * 2255319865002370349789 * 2 := rfl
  have hBridge16 : (q11EdgeS004G021082P02AtanReduced - ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13806430047629650211) (4510639730004740699578) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (2255319865002370349789 : Int) = (567281573762500000000 : Int) * 2255319865002370349789 * 2 := rfl
  have hBridge22 : (q11EdgeS004G021082P02AtanReduced * ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (567281573762500000000) (2255319865002370349789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2255319865002370349789 + (567281573762500000000 : Int) * 1) * (2255319865002370349789 : Int) = (2822601438764870349789 : Int) * 1 * 2255319865002370349789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P02AtanReduced * ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2822601438764870349789) (2255319865002370349789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4510639730004740699578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2255319865002370349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5645202877529740699578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2822601438764870349789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13806430047629650211 : Int) * 2255319865002370349789 * (5645202877529740699578 : Int) = (13806430047629650211 : Int) * 4510639730004740699578 * (2822601438764870349789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P02AtanReduced - ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P02AtanReduced * ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13806430047629650211) (5645202877529740699578) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P02AtanRatio = N3.frac (13806430047629650211) (5645202877529740699578) := rfl
  have hInt35 : (5645202877529740699578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5645202877529740699578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13806430047629650211 : Int) * 5645202877529740699578 = (13806430047629650211 : Int) * 5645202877529740699578 := rfl
  have hBridge38 : ((q11EdgeS004G021082P02AtanReduced - ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P02AtanReduced * ((q11EdgeS004G021082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P02AtanDown_exact : rdn q11EdgeS004G021082P02AtanRatio = q11EdgeS004G021082P02AtanDown := by
  have hBridge1 : q11EdgeS004G021082P02AtanRatio = N3.frac (13806430047629650211) (5645202877529740699578) := rfl
  have hInt2 : 0 < (5645202877529740699578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2689067285 : Int) * 5645202877529740699578 ≤ (13806430047629650211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291666584129898755006 rfl
  have hInt4 : (13806430047629650211 : Int) * 1099511627776 < ((2689067285 : Int)+1) * 5645202877529740699578 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5353536293399841944571 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P02AtanRatio) = N3.frac (2689067285) 1099511627776 := root129_rdn_cert (2689067285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2689067285 : Int) * 1099511627776 = (2689067285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P02AtanRatio) = q11EdgeS004G021082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P02AtanUp_exact : rup q11EdgeS004G021082P02AtanRatio = q11EdgeS004G021082P02AtanUp := by
  have hBridge1 : q11EdgeS004G021082P02AtanRatio = N3.frac (13806430047629650211) (5645202877529740699578) := rfl
  have hInt2 : 0 < (5645202877529740699578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2689067286 : Int)-1) * 5645202877529740699578 < (13806430047629650211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291666584129898755005 rfl
  have hInt4 : (13806430047629650211 : Int) * 1099511627776 ≤ (2689067286 : Int) * 5645202877529740699578 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5353536293399841944572 rfl
  have hBridge5 : (rup q11EdgeS004G021082P02AtanRatio) = N3.frac (2689067286) 1099511627776 := root129_rup_cert (2689067286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P02AtanUp = N3.frac (1344533643) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2689067286 : Int) * 549755813888 = (1344533643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P02AtanRatio) = q11EdgeS004G021082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P02AtanH0 : Rat := ((1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G021082P02AtanH1 : Rat := ((493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G021082P02AtanH2 : Rat := ((1224419784637232280917961917896303196188905466486672508481479518494362210893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G021082P02AtanH3 : Rat := ((144687988977159726468907334386569757919491317702799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G021082P02AtanH4 : Rat := ((13298118936015151606326911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P02AtanP1 : Rat := ((7231082863257271225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082P02AtanP2 : Rat := ((52288559375292975861547222833213000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082P02AtanP3 : Rat := ((378102905643091365080673642328284520461894468731719515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082P02AtanP4 : Rat := ((2734093441543538962088993315817076747887187548088195489749931910516250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082P02AtanP5 : Rat := ((19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082P02AtanP6 : Rat := ((142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082P02AtanH6_exact : hsum (-q11EdgeS004G021082P02AtanDown ^ 2) 6 0 = q11EdgeS004G021082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge8 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (-7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P02AtanH5_exact : hsum (-q11EdgeS004G021082P02AtanDown ^ 2) 5 1 = q11EdgeS004G021082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge8 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (-7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7231082863257271225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH6)) = q11EdgeS004G021082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P02AtanDown ^ 2) 5 0 q11EdgeS004G021082P02AtanH6 q11EdgeS004G021082P02AtanH5 q11EdgeS004G021082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e2f285219babb11 : q11EdgeS004G021082P02AtanH4 = N3.frac (13298118936015151606326911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanH4_exact : hsum (-q11EdgeS004G021082P02AtanDown ^ 2) 4 2 = q11EdgeS004G021082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge8 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (-7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P02AtanH4 = N3.frac (13298118936015151606326911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e2f285219babb11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7231082863257271225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7231082863257271225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH5) = N3.frac (-7231082863257271225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7231082863257271225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298118936015151606326911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH5)) = N3.frac (13298118936015151606326911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298118936015151606326911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298118936015151606326911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH5)) = q11EdgeS004G021082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P02AtanDown ^ 2) 4 1 q11EdgeS004G021082P02AtanH5 q11EdgeS004G021082P02AtanH4 q11EdgeS004G021082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2c5319ab359b7ba : q11EdgeS004G021082P02AtanH3 = N3.frac (144687988977159726468907334386569757919491317702799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanH3_exact : hsum (-q11EdgeS004G021082P02AtanDown ^ 2) 3 3 = q11EdgeS004G021082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge8 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (-7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P02AtanH3 = N3.frac (144687988977159726468907334386569757919491317702799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2c5319ab359b7ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P02AtanH4 = N3.frac (13298118936015151606326911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e2f285219babb11
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7231082863257271225 : Int) * (13298118936015151606326911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-96159799951776179637721763180146635143435975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH4) = N3.frac (-96159799951776179637721763180146635143435975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-96159799951776179637721763180146635143435975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687988977159726468907334386569757919491317702799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH4)) = N3.frac (144687988977159726468907334386569757919491317702799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687988977159726468907334386569757919491317702799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687988977159726468907334386569757919491317702799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH4)) = q11EdgeS004G021082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P02AtanDown ^ 2) 3 2 q11EdgeS004G021082P02AtanH4 q11EdgeS004G021082P02AtanH3 q11EdgeS004G021082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84bd72c7adcd568d : q11EdgeS004G021082P02AtanH2 = N3.frac (1224419784637232280917961917896303196188905466486672508481479518494362210893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanH2_exact : hsum (-q11EdgeS004G021082P02AtanDown ^ 2) 2 4 = q11EdgeS004G021082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge8 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (-7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P02AtanH2 = N3.frac (1224419784637232280917961917896303196188905466486672508481479518494362210893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84bd72c7adcd568d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P02AtanH3 = N3.frac (144687988977159726468907334386569757919491317702799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2c5319ab359b7ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7231082863257271225 : Int) * (144687988977159726468907334386569757919491317702799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1046250837611896652650023707867055908174809626285899358715800284658775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH3) = N3.frac (-1046250837611896652650023707867055908174809626285899358715800284658775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1046250837611896652650023707867055908174809626285899358715800284658775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224419784637232280917961917896303196188905466486672508481479518494362210893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH3)) = N3.frac (1224419784637232280917961917896303196188905466486672508481479518494362210893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224419784637232280917961917896303196188905466486672508481479518494362210893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224419784637232280917961917896303196188905466486672508481479518494362210893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH3)) = q11EdgeS004G021082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P02AtanDown ^ 2) 2 3 q11EdgeS004G021082P02AtanH3 q11EdgeS004G021082P02AtanH2 q11EdgeS004G021082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ed376f94586105d : q11EdgeS004G021082P02AtanH1 = N3.frac (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanH1_exact : hsum (-q11EdgeS004G021082P02AtanDown ^ 2) 1 5 = q11EdgeS004G021082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge8 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (-7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P02AtanH1 = N3.frac (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ed376f94586105d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P02AtanH2 = N3.frac (1224419784637232280917961917896303196188905466486672508481479518494362210893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84bd72c7adcd568d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7231082863257271225 : Int) * (1224419784637232280917961917896303196188905466486672508481479518494362210893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1770776184424689799240826652581575848026850515138746686949174276300185454167723789649830090785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH2) = N3.frac (-1770776184424689799240826652581575848026850515138746686949174276300185454167723789649830090785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1770776184424689799240826652581575848026850515138746686949174276300185454167723789649830090785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH2)) = N3.frac (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH2)) = q11EdgeS004G021082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P02AtanDown ^ 2) 1 4 q11EdgeS004G021082P02AtanH2 q11EdgeS004G021082P02AtanH1 q11EdgeS004G021082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_95b3d1bad2e7c834 : q11EdgeS004G021082P02AtanH0 = N3.frac (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanH0_exact : hsum (-q11EdgeS004G021082P02AtanDown ^ 2) 0 6 = q11EdgeS004G021082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge8 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (-7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P02AtanH0 = N3.frac (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95b3d1bad2e7c834
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P02AtanH1 = N3.frac (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ed376f94586105d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7231082863257271225 : Int) * (493411234521545804343450773298513956897376717813871651111079662232656456469873799331514592252258271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3567897522487364382791598231060032158260647410209659427509297136672510497120791667678979631819160296732223867396551975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH1) = N3.frac (-3567897522487364382791598231060032158260647410209659427509297136672510497120791667678979631819160296732223867396551975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3567897522487364382791598231060032158260647410209659427509297136672510497120791667678979631819160296732223867396551975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH1)) = N3.frac (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P02AtanDown ^ 2)) * q11EdgeS004G021082P02AtanH1)) = q11EdgeS004G021082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P02AtanDown ^ 2) 0 5 q11EdgeS004G021082P02AtanH1 q11EdgeS004G021082P02AtanH0 q11EdgeS004G021082P02AtanH1_exact hBridge33
theorem q11EdgeS004G021082P02AtanP0_exact : (q11EdgeS004G021082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c2669bc16ad94785 : q11EdgeS004G021082P02AtanP1 = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanP1_exact : (q11EdgeS004G021082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P02AtanP1 = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2669bc16ad94785
  have hBridge2 : q11EdgeS004G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge10 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7231082863257271225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02AtanP0 * (q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7231082863257271225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7231082863257271225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P02AtanP0 * (q11EdgeS004G021082P02AtanDown ^ 2)) = q11EdgeS004G021082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02AtanDown ^ 2) 0 q11EdgeS004G021082P02AtanP0 q11EdgeS004G021082P02AtanP1 q11EdgeS004G021082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e67076e15e72ce26 : q11EdgeS004G021082P02AtanP2 = N3.frac (52288559375292975861547222833213000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanP2_exact : (q11EdgeS004G021082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P02AtanP2 = N3.frac (52288559375292975861547222833213000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67076e15e72ce26
  have hBridge2 : q11EdgeS004G021082P02AtanP1 = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2669bc16ad94785
  have hBridge3 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge10 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7231082863257271225 : Int) * (7231082863257271225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (52288559375292975861547222833213000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02AtanP1 * (q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (52288559375292975861547222833213000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52288559375292975861547222833213000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (52288559375292975861547222833213000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P02AtanP1 * (q11EdgeS004G021082P02AtanDown ^ 2)) = q11EdgeS004G021082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02AtanDown ^ 2) 1 q11EdgeS004G021082P02AtanP1 q11EdgeS004G021082P02AtanP2 q11EdgeS004G021082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8b653bb8b3ad545 : q11EdgeS004G021082P02AtanP3 = N3.frac (378102905643091365080673642328284520461894468731719515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanP3_exact : (q11EdgeS004G021082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P02AtanP3 = N3.frac (378102905643091365080673642328284520461894468731719515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8b653bb8b3ad545
  have hBridge2 : q11EdgeS004G021082P02AtanP2 = N3.frac (52288559375292975861547222833213000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67076e15e72ce26
  have hBridge3 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge10 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52288559375292975861547222833213000625 : Int) * (7231082863257271225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (378102905643091365080673642328284520461894468731719515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02AtanP2 * (q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (378102905643091365080673642328284520461894468731719515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378102905643091365080673642328284520461894468731719515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (378102905643091365080673642328284520461894468731719515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P02AtanP2 * (q11EdgeS004G021082P02AtanDown ^ 2)) = q11EdgeS004G021082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02AtanDown ^ 2) 2 q11EdgeS004G021082P02AtanP2 q11EdgeS004G021082P02AtanP3 q11EdgeS004G021082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bab0161a73ca179a : q11EdgeS004G021082P02AtanP4 = N3.frac (2734093441543538962088993315817076747887187548088195489749931910516250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanP4_exact : (q11EdgeS004G021082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P02AtanP4 = N3.frac (2734093441543538962088993315817076747887187548088195489749931910516250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bab0161a73ca179a
  have hBridge2 : q11EdgeS004G021082P02AtanP3 = N3.frac (378102905643091365080673642328284520461894468731719515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8b653bb8b3ad545
  have hBridge3 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge10 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (378102905643091365080673642328284520461894468731719515625 : Int) * (7231082863257271225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2734093441543538962088993315817076747887187548088195489749931910516250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02AtanP3 * (q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (2734093441543538962088993315817076747887187548088195489749931910516250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2734093441543538962088993315817076747887187548088195489749931910516250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2734093441543538962088993315817076747887187548088195489749931910516250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P02AtanP3 * (q11EdgeS004G021082P02AtanDown ^ 2)) = q11EdgeS004G021082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02AtanDown ^ 2) 3 q11EdgeS004G021082P02AtanP3 q11EdgeS004G021082P02AtanP4 q11EdgeS004G021082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_25ad13f4d4631421 : q11EdgeS004G021082P02AtanP5 = N3.frac (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanP5_exact : (q11EdgeS004G021082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P02AtanP5 = N3.frac (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25ad13f4d4631421
  have hBridge2 : q11EdgeS004G021082P02AtanP4 = N3.frac (2734093441543538962088993315817076747887187548088195489749931910516250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bab0161a73ca179a
  have hBridge3 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge10 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2734093441543538962088993315817076747887187548088195489749931910516250390625 : Int) * (7231082863257271225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02AtanP4 * (q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P02AtanP4 * (q11EdgeS004G021082P02AtanDown ^ 2)) = q11EdgeS004G021082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02AtanDown ^ 2) 4 q11EdgeS004G021082P02AtanP4 q11EdgeS004G021082P02AtanP5 q11EdgeS004G021082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a494772d81334af1 : q11EdgeS004G021082P02AtanP6 = N3.frac (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanP6_exact : (q11EdgeS004G021082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P02AtanP6 = N3.frac (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a494772d81334af1
  have hBridge2 : q11EdgeS004G021082P02AtanP5 = N3.frac (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25ad13f4d4631421
  have hBridge3 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2689067285 : Int) * (2689067285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7231082863257271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P02AtanDown ^ 2) = (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanDown) := pow_two q11EdgeS004G021082P02AtanDown
  have hBridge10 : (q11EdgeS004G021082P02AtanDown ^ 2) = N3.frac (7231082863257271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19770456231689580426104898406538274383779884547095491720826021255238347608950599479777822265625 : Int) * (7231082863257271225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P02AtanP5 * (q11EdgeS004G021082P02AtanDown ^ 2)) = N3.frac (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P02AtanP5 * (q11EdgeS004G021082P02AtanDown ^ 2)) = q11EdgeS004G021082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P02AtanDown ^ 2) 5 q11EdgeS004G021082P02AtanP5 q11EdgeS004G021082P02AtanP6 q11EdgeS004G021082P02AtanP5_exact hBridge19
def q11EdgeS004G021082P02AtanSeries : QI := ⟨((75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815 : Rat) / (9009 * 2 ^ 520)), ((75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G021082P02AtanShifted : QI := ⟨((6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G021082P02AtanPositive : QI := ⟨((3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G021082P02AtanValue : QI := ⟨((1214633826967 : Rat) / 1099511627776), ((1214633826969 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_019d9ae4ef89d7b0 : q11EdgeS004G021082P02AtanSeries.lo = N3.frac (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffbfb3a6762914e5 : q11EdgeS004G021082P02AtanSeries.hi = N3.frac (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanSeries_exact : atser q11EdgeS004G021082P02AtanRatio = q11EdgeS004G021082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P02AtanRatio q11EdgeS004G021082P02AtanDown q11EdgeS004G021082P02AtanUp q11EdgeS004G021082P02AtanH0 q11EdgeS004G021082P02AtanP6 q11EdgeS004G021082P02AtanSeries
    q11EdgeS004G021082P02AtanDown_exact q11EdgeS004G021082P02AtanUp_exact q11EdgeS004G021082P02AtanH0_exact q11EdgeS004G021082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P02AtanDown = N3.frac (2689067285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P02AtanUp = N3.frac (1344533643) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082P02AtanH0 = N3.frac (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95b3d1bad2e7c834
  have hBridge7 : q11EdgeS004G021082P02AtanP6 = N3.frac (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a494772d81334af1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2689067285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2689067285 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2689067285 : Int) * (1789495597616705165267169194599856168878327853783241684732219424785532129547173827086676550843503698024784165953246616357593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (4812074068202605829410462965758271889436146577112778695661695240632292590881687002627028772249904949134966219850886315584149197645005 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanH0) = N3.frac (4812074068202605829410462965758271889436146577112778695661695240632292590881687002627028772249904949134966219850886315584149197645005) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2689067285 : Int) * (142961807255748452048403030883834952241693258172721897634813249850222032875730912668128667325067574546484619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (384433918895908790592751826844565205412674753557325334332895187256763218592322467719056861474487675127250501086739501953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanP6) = N3.frac (384433918895908790592751826844565205412674753557325334332895187256763218592322467719056861474487675127250501086739501953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (384433918895908790592751826844565205412674753557325334332895187256763218592322467719056861474487675127250501086739501953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (384433918895908790592751826844565205412674753557325334332895187256763218592322467719056861474487675127250501086739501953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanP6) / (13 : Rat)) = N3.frac (384433918895908790592751826844565205412674753557325334332895187256763218592322467719056861474487675127250501086739501953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((4812074068202605829410462965758271889436146577112778695661695240632292590881687002627028772249904949134966219850886315584149197645005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (384433918895908790592751826844565205412674753557325334332895187256763218592322467719056861474487675127250501086739501953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanH0) - ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanP6) / (13 : Rat))) = N3.frac (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((4812074068202605829410462965758271889436146577112778695661695240632292590881687002627028772249904949134966219850886315584149197645005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (384433918895908790592751826844565205412674753557325334332895187256763218592322467719056861474487675127250501086739501953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (75626727630325796904441497500577962551489997595938674678224161295295707747137752223652513395264404936558727724377405001277407577916719983348924168711231177065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanH0) + ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanP6) / (13 : Rat))) = N3.frac (75626727630325796904441497500577962551489997595938674678224161295295707747137752223652513395264404936558727724377405001277407577916719983348924168711231177065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1344533643 : Int) * 1099511627776 - (2689067285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G021082P02AtanUp - q11EdgeS004G021082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((75626727630325796904441497500577962551489997595938674678224161295295707747137752223652513395264404936558727724377405001277407577916719983348924168711231177065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanH0) + ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P02AtanUp - q11EdgeS004G021082P02AtanDown)) = N3.frac (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082P02AtanSeries.lo = N3.frac (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_019d9ae4ef89d7b0
  have hBridge52 : q11EdgeS004G021082P02AtanSeries.hi = N3.frac (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffbfb3a6762914e5
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanH0) - ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanP6) / (13 : Rat))) = q11EdgeS004G021082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanH0) + ((q11EdgeS004G021082P02AtanDown * q11EdgeS004G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P02AtanUp - q11EdgeS004G021082P02AtanDown)) = q11EdgeS004G021082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_79db8014edc9aeec : q11EdgeS004G021082P02AtanShifted.lo = N3.frac (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ad99e01b1273d4f : q11EdgeS004G021082P02AtanShifted.hi = N3.frac (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanShifted_exact : atanS q11EdgeS004G021082P02AtanReduced = q11EdgeS004G021082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P02AtanReduced q11EdgeS004G021082P02AtanRatio q11EdgeS004G021082P02AtanIndex q11EdgeS004G021082P02AtanSeries q11EdgeS004G021082P02AtanShifted
    q11EdgeS004G021082P02AtanIndex_exact q11EdgeS004G021082P02AtanRatio_exact q11EdgeS004G021082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P02AtanSeries.lo = N3.frac (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_019d9ae4ef89d7b0
  have hBridge9 : q11EdgeS004G021082P02AtanSeries.hi = N3.frac (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffbfb3a6762914e5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (75626727630325796904441497500577429726078407866354913124192154727921005779929321770739128002534867062737758765437146388467403937998993614154417947761524145815 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G021082P02AtanSeries.lo) = N3.frac (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (75626727658449629594238271513094771994696632844427795345492886393385852796402726218679781866928242619057726892556285823750159843581810796243632331035599372649 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G021082P02AtanSeries.hi) = N3.frac (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P02AtanShifted.lo = N3.frac (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79db8014edc9aeec
  have hBridge21 : q11EdgeS004G021082P02AtanShifted.hi = N3.frac (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ad99e01b1273d4f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G021082P02AtanSeries.lo) = q11EdgeS004G021082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G021082P02AtanSeries.hi) = q11EdgeS004G021082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_21c15551c888d0e6 : q11EdgeS004G021082P02AtanPositive.lo = N3.frac (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce0a6c1dc2a46824 : q11EdgeS004G021082P02AtanPositive.hi = N3.frac (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P02AtanPositive_exact : atanP q11EdgeS004G021082P02AtanMagnitude = q11EdgeS004G021082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P02AtanMagnitude q11EdgeS004G021082P02AtanReduced q11EdgeS004G021082P02AtanShifted q11EdgeS004G021082P02AtanPositive
    q11EdgeS004G021082P02AtanReduced_exact q11EdgeS004G021082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P02AtanMagnitude = N3.frac (2255319865002370349789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (2255319865002370349789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120756717477370349788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P02AtanShifted.lo = N3.frac (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79db8014edc9aeec
  have hBridge24 : q11EdgeS004G021082P02AtanShifted.hi = N3.frac (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ad99e01b1273d4f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1374508012345047714755053672059867000263435159678150693333139166073651756483702149605574396726216429650672577630001773633250085617096103532154752571495630050219727696390720281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P02AtanShifted.hi) = N3.frac (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6872540061711828085302940529473254834629327613267531583860591144119975221554495757650521208325330291810384011068863266188817229566610286648850244496282205060245643701204600963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P02AtanShifted.lo) = N3.frac (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P02AtanPositive.lo = N3.frac (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21c15551c888d0e6
  have hBridge46 : q11EdgeS004G021082P02AtanPositive.hi = N3.frac (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0a6c1dc2a46824
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P02AtanShifted.hi) = q11EdgeS004G021082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P02AtanShifted.lo) = q11EdgeS004G021082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P02AtanValue_exact : atanI q11EdgeS004G021082P02AtanArgument = q11EdgeS004G021082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P02AtanArgument q11EdgeS004G021082P02AtanMagnitude q11EdgeS004G021082P02AtanPositive q11EdgeS004G021082P02AtanValue
    q11EdgeS004G021082P02AtanMagnitude_exact q11EdgeS004G021082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P02AtanArgument = N3.frac (2255319865002370349789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (2255319865002370349789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2255319865002370349789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P02AtanPositive.lo = N3.frac (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21c15551c888d0e6
  have hBridge10 : q11EdgeS004G021082P02AtanPositive.hi = N3.frac (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0a6c1dc2a46824
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1214633826967 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1017909336088237635843684672422636044360143005890987526542710963595363658310041676457897338201663598325776434321526336792205024004646778787436961074005881274081172486331826176 rfl
  have hInt13 : (3257766583347051671239540053513212691122451403108234618244417299260871674353238180916146792813761040646662787569568845248795757474850315549266001824227358778477256250038482151 : Int) * 1099511627776 < ((1214633826967 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1931088262565396574851197925449348031871829813389209542302786229922443278870929630036440687974743456851457379408992531179998802417541371814306709431262957125918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P02AtanPositive.lo) = N3.frac (1214633826967) 1099511627776 := root129_rdn_cert (1214633826967 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1214633826969 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5089546777714902679313877626658911175727951566832313504986023237211888565631368817319512780688336263837639036153292833679945428671443016851940355525895918205000089241839992831 rfl
  have hInt17 : (16288832916748668844743753038358484477567477265611194575932990503034646859351343324796029912804081342338651265583400004600842831236384780457558623142887442848282867793573132157 : Int) * 1099511627776 ≤ (1214633826969 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9655441215553268374160535362701009205431912529568671839241462730377146120273487715152177350193699012048530032499301506181073703439497736156777997000448273794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G021082P02AtanPositive.hi) = N3.frac (1214633826969) 1099511627776 := root129_rup_cert (1214633826969 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P02AtanValue.lo = N3.frac (1214633826967) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G021082P02AtanValue.hi = N3.frac (1214633826969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1214633826967 : Int) * 1099511627776 = (1214633826967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P02AtanPositive.lo) = q11EdgeS004G021082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1214633826969 : Int) * 1099511627776 = (1214633826969 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P02AtanPositive.hi) = q11EdgeS004G021082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P02 : EV := ⟨⟨((96666349445 : Rat) / 549755813888), ((6041646841 : Rat) / 34359738368)⟩, ⟨((153116015003 : Rat) / 274877906944), ((1224928120049 : Rat) / 2199023255552)⟩, ⟨((1214633826967 : Rat) / 1099511627776), ((1214633826969 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082P02AtU_exact : edge q11EdgeS004G021082P02U q11EdgeS004G021082Y = q11EdgeS004G021082P02 := by
  refine q11Edge082_exact q11EdgeS004G021082P02U q11EdgeS004G021082Y q11EdgeS004G021082P02LogArgument q11EdgeS004G021082P02AtanArgument q11EdgeS004G021082P02LogValue q11EdgeS004G021082P02AtanValue q11EdgeS004G021082P02
    q11EdgeS004G021082P02LogArgument_exact q11EdgeS004G021082P02AtanArgument_exact q11EdgeS004G021082P02LogValue_exact q11EdgeS004G021082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P02U = N3.frac (2255319865002370349789) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (2255319865002370349789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2255319865002370349789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P02LogValue.lo = N3.frac (153116015003) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G021082P02LogValue.hi = N3.frac (1224928120049) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (153116015003 : Int) * (274877906944 : Int) = (153116015003 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.lo) = N3.frac (153116015003) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1224928120049 : Int) * (2199023255552 : Int) = (1224928120049 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.hi) = N3.frac (1224928120049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P02AtanValue.lo = N3.frac (1214633826967) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G021082P02AtanValue.hi = N3.frac (1214633826969) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((153116015003 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-121761891941 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.lo) - (1 : Rat)) = N3.frac (-121761891941) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2255319865002370349789 : Int) * (-121761891941 : Int) * (397575310881593049294485585920000 : Int) = (-274612013694809326239870590150449 : Int) * 1446370555210134805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.lo) - (1 : Rat))) = N3.frac (-274612013694809326239870590150449) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (1214633826967 : Int) * (4969691386019913116181069824 : Int) = (4306496180668799200958359375 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.lo) = N3.frac (4306496180668799200958359375) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-274612013694809326239870590150449 : Int) * 4969691386019913116181069824 + (4306496180668799200958359375 : Int) * 397575310881593049294485585920000) * (397575310881593049294485585920000 : Int) = (69907680758694609836798159849551 : Int) * 397575310881593049294485585920000 * 4969691386019913116181069824 := rfl
  have hBridge57 : ((q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.lo)) = N3.frac (69907680758694609836798159849551) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1224928120049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-974095135503 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.hi) - (1 : Rat)) = N3.frac (-974095135503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2255319865002370349789 : Int) * (-974095135503 : Int) * (3180602487052744394355884687360000 : Int) = (-2196896109502091613293905462458867 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.hi) - (1 : Rat))) = N3.frac (-2196896109502091613293905462458867) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (1214633826969 : Int) * (4969691386019913116181069824 : Int) = (4306496180675890220630390625 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.hi) = N3.frac (4306496180675890220630390625) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2196896109502091613293905462458867 : Int) * 4969691386019913116181069824 + (4306496180675890220630390625 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (559261446130478127909544537541133 : Int) * 3180602487052744394355884687360000 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.hi)) = N3.frac (559261446130478127909544537541133) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (397575310881593049294485585920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (193332698890 : Int) * 397575310881593049294485585920000 ≤ (69907680758694609836798159849551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268095683767457720024683643928576 rfl
  have hInt80 : (69907680758694609836798159849551 : Int) * 1099511627776 < ((193332698890 : Int)+1) * 397575310881593049294485585920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129479627114135329269801941991423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.lo))) = N3.frac (193332698890) 1099511627776 := root129_rdn_cert (193332698890 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((193332698912 : Int)-1) * 3180602487052744394355884687360000 < (559261446130478127909544537541133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2335735132739148516214037920350207 rfl
  have hInt84 : (559261446130478127909544537541133 : Int) * 1099511627776 ≤ (193332698912 : Int) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 844867354313595878141846767009792 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.hi))) = N3.frac (193332698912) 1099511627776 := root129_rup_cert (193332698912 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P02.g.lo = N3.frac (96666349445) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (193332698890 : Int) * 549755813888 = (96666349445 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.lo))) = q11EdgeS004G021082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P02.g.hi = N3.frac (6041646841) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (193332698912 : Int) * 34359738368 = (6041646841 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P02AtanValue.hi))) = q11EdgeS004G021082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P02.l.lo = N3.frac (153116015003) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (153116015003 : Int) * 274877906944 = (153116015003 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.lo) = q11EdgeS004G021082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P02.l.hi = N3.frac (1224928120049) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1224928120049 : Int) * 2199023255552 = (1224928120049 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P02LogValue.hi) = q11EdgeS004G021082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P02.a.lo = N3.frac (1214633826967) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1214633826967 : Int) * 1099511627776 = (1214633826967 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G021082P02AtanValue.lo = q11EdgeS004G021082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P02.a.hi = N3.frac (1214633826969) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1214633826969 : Int) * 1099511627776 = (1214633826969 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082P02AtanValue.hi = q11EdgeS004G021082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P02_exact : edge (q11EdgeS004G021082X - pinnedEdge 2) q11EdgeS004G021082Y = q11EdgeS004G021082P02 := by
  rw [q11EdgeS004G021082P02U_exact]
  exact q11EdgeS004G021082P02AtU_exact

end Li2Lean.P0.Q11Data
end
