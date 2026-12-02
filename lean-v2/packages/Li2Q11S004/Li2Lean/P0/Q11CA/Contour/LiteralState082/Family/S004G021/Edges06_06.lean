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
def q11EdgeS004G021082P06U : Rat := ((1532134587397302947289 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082P06LogArgument : Rat := ((3634669929620938656900504201210525912449521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082P06AtanArgument : Rat := ((1532134587397302947289 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082P06U_exact : q11EdgeS004G021082X - pinnedEdge 6 = q11EdgeS004G021082P06U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (32 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (1532134587397302947289 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 6) = N3.frac (1532134587397302947289) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P06U = N3.frac (1532134587397302947289) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1532134587397302947289 : Int) * 1446370555210134805000 = (1532134587397302947289 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 6) = q11EdgeS004G021082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P06LogArgument_exact : q11EdgeS004G021082P06U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P06LogArgument := by
  have hBridge1 : q11EdgeS004G021082P06U = N3.frac (1532134587397302947289) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1532134587397302947289 : Int) * (1532134587397302947289 : Int) * (2091987782978873614109490186272388025000000 : Int) = (2347436393899103743274879201210525912449521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082P06U * q11EdgeS004G021082P06U) = N3.frac (2347436393899103743274879201210525912449521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06U ^ 2) = (q11EdgeS004G021082P06U * q11EdgeS004G021082P06U) := pow_two q11EdgeS004G021082P06U
  have hBridge8 : (q11EdgeS004G021082P06U ^ 2) = N3.frac (2347436393899103743274879201210525912449521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2347436393899103743274879201210525912449521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (3634669929620938656900504201210525912449521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P06U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (3634669929620938656900504201210525912449521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P06LogArgument = N3.frac (3634669929620938656900504201210525912449521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3634669929620938656900504201210525912449521 : Int) * 2091987782978873614109490186272388025000000 = (3634669929620938656900504201210525912449521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082P06U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P06AtanArgument_exact : q11EdgeS004G021082P06U / q11EdgeS004G021082Y = q11EdgeS004G021082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P06U = N3.frac (1532134587397302947289) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1532134587397302947289 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (1532134587397302947289 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P06U / q11EdgeS004G021082Y) = N3.frac (1532134587397302947289) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P06AtanArgument = N3.frac (1532134587397302947289) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532134587397302947289 : Int) * 1134563147525000000000 = (1532134587397302947289 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P06U / q11EdgeS004G021082Y) = q11EdgeS004G021082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P06LogK : Int := 1
def q11EdgeS004G021082P06LogDown : Rat := ((238789746005 : Rat) / 274877906944)
def q11EdgeS004G021082P06LogUp : Rat := ((955158984021 : Rat) / 1099511627776)
def q11EdgeS004G021082P06LogY : Rat := ((-36088160939 : Rat) / 513667652949)
theorem q11EdgeS004G021082P06LogK_exact : logRed q11EdgeS004G021082P06LogArgument = q11EdgeS004G021082P06LogK := by
  have hBridge1 : q11EdgeS004G021082P06LogArgument = N3.frac (3634669929620938656900504201210525912449521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-59047587787378634628462777592181878667119 : Int) * 3634669929620938656900504201210525912449521 + (102590700334699358805533599137624728359034 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P06LogArgument.num = (3634669929620938656900504201210525912449521 : Int) ∧ q11EdgeS004G021082P06LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (-59047587787378634628462777592181878667119) (102590700334699358805533599137624728359034) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3634669929620938656900504201210525912449521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3634669929620938656900504201210525912449521 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3634669929620938656900504201210525912449521 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3634669929620938656900504201210525912449521 : Int) * 1 * (4183975565957747228218980372544776050000000 : Int) = (3634669929620938656900504201210525912449521 : Int) * 2091987782978873614109490186272388025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P06LogArgument / pow2z (1 : Int)) = N3.frac (3634669929620938656900504201210525912449521) (4183975565957747228218980372544776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (3634669929620938656900504201210525912449521 : Int) * 3 ≤ (4 : Int) * 4183975565957747228218980372544776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5831892474968172942174408886547526462651437 rfl
  have hBridge42 : (q11EdgeS004G021082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4183975565957747228218980372544776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4183975565957747228218980372544776049999999 rfl
  have hInt45 : (2 : Int) * 4183975565957747228218980372544776050000000 ≤ (3634669929620938656900504201210525912449521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2536058656947321514263551858542025637348563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3634669929620938656900504201210525912449521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G021082P06LogDown_exact : rdn (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK) = q11EdgeS004G021082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogArgument = N3.frac (3634669929620938656900504201210525912449521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4183975565957747228218980372544776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3634669929620938656900504201210525912449521 : Int) * 1 * (4183975565957747228218980372544776050000000 : Int) = (3634669929620938656900504201210525912449521 : Int) * 2091987782978873614109490186272388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK) = N3.frac (3634669929620938656900504201210525912449521) (4183975565957747228218980372544776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4183975565957747228218980372544776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (955158984020 : Int) * 4183975565957747228218980372544776050000000 ≤ (3634669929620938656900504201210525912449521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1291280548104182427922581785971777141495296 rfl
  have hInt18 : (3634669929620938656900504201210525912449521 : Int) * 1099511627776 < ((955158984020 : Int)+1) * 4183975565957747228218980372544776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2892695017853564800296398586572998908504703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK)) = N3.frac (955158984020) 1099511627776 := root129_rdn_cert (955158984020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P06LogDown = N3.frac (238789746005) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (955158984020 : Int) * 274877906944 = (238789746005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK)) = q11EdgeS004G021082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P06LogUp_exact : rup (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK) = q11EdgeS004G021082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogArgument = N3.frac (3634669929620938656900504201210525912449521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4183975565957747228218980372544776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3634669929620938656900504201210525912449521 : Int) * 1 * (4183975565957747228218980372544776050000000 : Int) = (3634669929620938656900504201210525912449521 : Int) * 2091987782978873614109490186272388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK) = N3.frac (3634669929620938656900504201210525912449521) (4183975565957747228218980372544776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4183975565957747228218980372544776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((955158984021 : Int)-1) * 4183975565957747228218980372544776050000000 < (3634669929620938656900504201210525912449521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291280548104182427922581785971777141495295 rfl
  have hInt18 : (3634669929620938656900504201210525912449521 : Int) * 1099511627776 ≤ (955158984021 : Int) * 4183975565957747228218980372544776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2892695017853564800296398586572998908504704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK)) = N3.frac (955158984021) 1099511627776 := root129_rup_cert (955158984021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P06LogUp = N3.frac (955158984021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (955158984021 : Int) * 1099511627776 = (955158984021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P06LogArgument / pow2z q11EdgeS004G021082P06LogK)) = q11EdgeS004G021082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P06LogY_exact : logCoordinate q11EdgeS004G021082P06LogDown = q11EdgeS004G021082P06LogY := by
  have hBridge1 : q11EdgeS004G021082P06LogDown = N3.frac (238789746005) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((238789746005 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-36088160939 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P06LogDown - (1 : Rat)) = N3.frac (-36088160939) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((238789746005 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (513667652949 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P06LogDown + (1 : Rat)) = N3.frac (513667652949) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-36088160939 : Int) * 274877906944 * (513667652949 : Int) = (-36088160939 : Int) * 274877906944 * (513667652949 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P06LogDown - (1 : Rat)) / (q11EdgeS004G021082P06LogDown + (1 : Rat))) = N3.frac (-36088160939) (513667652949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P06LogDown = ((q11EdgeS004G021082P06LogDown - (1 : Rat)) / (q11EdgeS004G021082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P06LogDown = N3.frac (-36088160939) (513667652949) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt23 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-36088160939 : Int) * 513667652949 = (-36088160939 : Int) * 513667652949 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P06LogDown = q11EdgeS004G021082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P06LogH0 : Rat := ((493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292 : Rat) / 492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385)
def q11EdgeS004G021082P06LogH1 : Rat := ((623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667 : Rat) / 1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385)
def q11EdgeS004G021082P06LogH2 : Rat := ((1419444392420737856422874628263545296076679288053469858959711661443156832 : Rat) / 7072191904542021962559958854656368592748218004529168925247083753909873385)
def q11EdgeS004G021082P06LogH3 : Rat := ((768762761108523353755616521337732323857138357511 : Rat) / 5360676462744991096392659680335089653926143196477)
def q11EdgeS004G021082P06LogH4 : Rat := ((323791136976345542290900 : Rat) / 2902399034547477392362611)
def q11EdgeS004G021082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P06LogP1 : Rat := ((1302355359959165361721 : Rat) / 263854457686134308396601)
def q11EdgeS004G021082P06LogP2 : Rat := ((1696129483614367179929033816803376772081841 : Rat) / 69619174840844040212891684160195969531508353201)
def q11EdgeS004G021082P06LogP3 : Rat := ((2208963324169942435850921869615244400421159342464047396980608361 : Rat) / 18369329622187070032623269752354204137008358453322516688953464295869801)
def q11EdgeS004G021082P06LogP4 : Rat := ((2876855225185939863907847240542410126484054221076749457744402254991150300801201949281 : Rat) / 4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401)
def q11EdgeS004G021082P06LogP5 : Rat := ((3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601 : Rat) / 1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001)
def q11EdgeS004G021082P06LogP6 : Rat := ((4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321 : Rat) / 337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601)
theorem q11EdgeS004G021082P06LogH6_exact : hsum (q11EdgeS004G021082P06LogY ^ 2) 6 0 = q11EdgeS004G021082P06LogH6 := by
  have hBridge1 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt2 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge6 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge8 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P06LogH5_exact : hsum (q11EdgeS004G021082P06LogY ^ 2) 5 1 = q11EdgeS004G021082P06LogH5 := by
  have hBridge1 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt2 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge6 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge8 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1302355359959165361721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 263854457686134308396601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH6)) = q11EdgeS004G021082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 5 0 q11EdgeS004G021082P06LogH6 q11EdgeS004G021082P06LogH5 q11EdgeS004G021082P06LogH6_exact hBridge32
theorem q11EdgeS004G021082P06LogH4_exact : hsum (q11EdgeS004G021082P06LogY ^ 2) 4 2 = q11EdgeS004G021082P06LogH4 := by
  have hBridge1 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt2 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge6 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge8 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogH4 = N3.frac (323791136976345542290900) (2902399034547477392362611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2902399034547477392362611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1302355359959165361721 : Int) * (1 : Int) * (2902399034547477392362611 : Int) = (1302355359959165361721 : Int) * 263854457686134308396601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH5) = N3.frac (1302355359959165361721) (2902399034547477392362611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2902399034547477392362611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2902399034547477392362611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2902399034547477392362611 + (1302355359959165361721 : Int) * 9) * (2902399034547477392362611 : Int) = (323791136976345542290900 : Int) * 9 * 2902399034547477392362611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH5)) = N3.frac (323791136976345542290900) (2902399034547477392362611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2902399034547477392362611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2902399034547477392362611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323791136976345542290900 : Int) * 2902399034547477392362611 = (323791136976345542290900 : Int) * 2902399034547477392362611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH5)) = q11EdgeS004G021082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 4 1 q11EdgeS004G021082P06LogH5 q11EdgeS004G021082P06LogH4 q11EdgeS004G021082P06LogH5_exact hBridge32
theorem q11EdgeS004G021082P06LogH3_exact : hsum (q11EdgeS004G021082P06LogY ^ 2) 3 3 = q11EdgeS004G021082P06LogH3 := by
  have hBridge1 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt2 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge6 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge8 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogH3 = N3.frac (768762761108523353755616521337732323857138357511) (5360676462744991096392659680335089653926143196477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P06LogH4 = N3.frac (323791136976345542290900) (2902399034547477392362611) := rfl
  have hInt19 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2902399034547477392362611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (765810923249284442341808525762155664846591885211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1302355359959165361721 : Int) * (323791136976345542290900 : Int) * (765810923249284442341808525762155664846591885211 : Int) = (421691122748415916258285082225237001506638900 : Int) * 263854457686134308396601 * 2902399034547477392362611 := rfl
  have hBridge23 : ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH4) = N3.frac (421691122748415916258285082225237001506638900) (765810923249284442341808525762155664846591885211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (765810923249284442341808525762155664846591885211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5360676462744991096392659680335089653926143196477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 765810923249284442341808525762155664846591885211 + (421691122748415916258285082225237001506638900 : Int) * 7) * (5360676462744991096392659680335089653926143196477 : Int) = (768762761108523353755616521337732323857138357511 : Int) * 7 * 765810923249284442341808525762155664846591885211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH4)) = N3.frac (768762761108523353755616521337732323857138357511) (5360676462744991096392659680335089653926143196477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5360676462744991096392659680335089653926143196477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5360676462744991096392659680335089653926143196477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (768762761108523353755616521337732323857138357511 : Int) * 5360676462744991096392659680335089653926143196477 = (768762761108523353755616521337732323857138357511 : Int) * 5360676462744991096392659680335089653926143196477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH4)) = q11EdgeS004G021082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 3 2 q11EdgeS004G021082P06LogH4 q11EdgeS004G021082P06LogH3 q11EdgeS004G021082P06LogH4_exact hBridge32
theorem q11EdgeS004G021082P06LogH2_exact : hsum (q11EdgeS004G021082P06LogY ^ 2) 2 4 = q11EdgeS004G021082P06LogH2 := by
  have hBridge1 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt2 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge6 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge8 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogH2 = N3.frac (1419444392420737856422874628263545296076679288053469858959711661443156832) (7072191904542021962559958854656368592748218004529168925247083753909873385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P06LogH3 = N3.frac (768762761108523353755616521337732323857138357511) (5360676462744991096392659680335089653926143196477) := rfl
  have hInt19 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5360676462744991096392659680335089653926143196477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1414438380908404392511991770931273718549643600905833785049416750781974677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1302355359959165361721 : Int) * (768762761108523353755616521337732323857138357511 : Int) * (1414438380908404392511991770931273718549643600905833785049416750781974677 : Int) = (1001202302466692782176571466454315505407137429527214782058982132236431 : Int) * 263854457686134308396601 * 5360676462744991096392659680335089653926143196477 := rfl
  have hBridge23 : ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH3) = N3.frac (1001202302466692782176571466454315505407137429527214782058982132236431) (1414438380908404392511991770931273718549643600905833785049416750781974677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1414438380908404392511991770931273718549643600905833785049416750781974677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7072191904542021962559958854656368592748218004529168925247083753909873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1414438380908404392511991770931273718549643600905833785049416750781974677 + (1001202302466692782176571466454315505407137429527214782058982132236431 : Int) * 5) * (7072191904542021962559958854656368592748218004529168925247083753909873385 : Int) = (1419444392420737856422874628263545296076679288053469858959711661443156832 : Int) * 5 * 1414438380908404392511991770931273718549643600905833785049416750781974677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH3)) = N3.frac (1419444392420737856422874628263545296076679288053469858959711661443156832) (7072191904542021962559958854656368592748218004529168925247083753909873385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7072191904542021962559958854656368592748218004529168925247083753909873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7072191904542021962559958854656368592748218004529168925247083753909873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1419444392420737856422874628263545296076679288053469858959711661443156832 : Int) * 7072191904542021962559958854656368592748218004529168925247083753909873385 = (1419444392420737856422874628263545296076679288053469858959711661443156832 : Int) * 7072191904542021962559958854656368592748218004529168925247083753909873385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH3)) = q11EdgeS004G021082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 2 3 q11EdgeS004G021082P06LogH3 q11EdgeS004G021082P06LogH2 q11EdgeS004G021082P06LogH3_exact hBridge32
theorem q11EdgeS004G021082P06LogH1_exact : hsum (q11EdgeS004G021082P06LogY ^ 2) 1 5 = q11EdgeS004G021082P06LogH1 := by
  have hBridge1 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt2 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge6 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge8 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogH1 = N3.frac (623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667) (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P06LogH2 = N3.frac (1419444392420737856422874628263545296076679288053469858959711661443156832) (7072191904542021962559958854656368592748218004529168925247083753909873385) := rfl
  have hInt19 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7072191904542021962559958854656368592748218004529168925247083753909873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1302355359959165361721 : Int) * (1419444392420737856422874628263545296076679288053469858959711661443156832 : Int) * (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) = (1848621012633128824145585439181725786641741779749997280839469818633551662546650099645412427872 : Int) * 263854457686134308396601 * 7072191904542021962559958854656368592748218004529168925247083753909873385 := rfl
  have hBridge23 : ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH2) = N3.frac (1848621012633128824145585439181725786641741779749997280839469818633551662546650099645412427872) (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 + (1848621012633128824145585439181725786641741779749997280839469818633551662546650099645412427872 : Int) * 3) * (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) = (623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667 : Int) * 3 * 1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH2)) = N3.frac (623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667) (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667 : Int) * 1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 = (623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667 : Int) * 1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH2)) = q11EdgeS004G021082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 1 4 q11EdgeS004G021082P06LogH2 q11EdgeS004G021082P06LogH1 q11EdgeS004G021082P06LogH2_exact hBridge32
theorem q11EdgeS004G021082P06LogH0_exact : hsum (q11EdgeS004G021082P06LogY ^ 2) 0 6 = q11EdgeS004G021082P06LogH0 := by
  have hBridge1 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt2 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge6 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge8 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P06LogH0 = N3.frac (493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292) (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P06LogH1 = N3.frac (623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667) (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385) := rfl
  have hInt19 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1302355359959165361721 : Int) * (623858407554367975452249902530130987870907569511906739432719826443698796451492942855979503882667 : Int) * (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) = (812485340934020591832790507315539477349240555430206878971864265058903446014170714818734251840687038311833416997189907 : Int) * 263854457686134308396601 * 1866029359625204539884312951272847786252797483196470226455641069875195734366838878269002274364385 := rfl
  have hBridge23 : ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH1) = N3.frac (812485340934020591832790507315539477349240555430206878971864265058903446014170714818734251840687038311833416997189907) (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 + (812485340934020591832790507315539477349240555430206878971864265058903446014170714818734251840687038311833416997189907 : Int) * 1) * (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) = (493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292 : Int) * 1 * 492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH1)) = N3.frac (493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292) (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292 : Int) * 492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 = (493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292 : Int) * 492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P06LogY ^ 2) * q11EdgeS004G021082P06LogH1)) = q11EdgeS004G021082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 0 5 q11EdgeS004G021082P06LogH1 q11EdgeS004G021082P06LogH0 q11EdgeS004G021082P06LogH1_exact hBridge32
theorem q11EdgeS004G021082P06LogP0_exact : (q11EdgeS004G021082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P06LogP0 := by
  have hBridge1 : q11EdgeS004G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P06LogP1_exact : (q11EdgeS004G021082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P06LogP1 := by
  have hBridge1 : q11EdgeS004G021082P06LogP1 = N3.frac (1302355359959165361721) (263854457686134308396601) := rfl
  have hBridge2 : q11EdgeS004G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt4 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge8 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge10 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1302355359959165361721 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 1 * 263854457686134308396601 := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogP0 * (q11EdgeS004G021082P06LogY ^ 2)) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1302355359959165361721 : Int) * 263854457686134308396601 = (1302355359959165361721 : Int) * 263854457686134308396601 := rfl
  have hBridge19 : (q11EdgeS004G021082P06LogP0 * (q11EdgeS004G021082P06LogY ^ 2)) = q11EdgeS004G021082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 0 q11EdgeS004G021082P06LogP0 q11EdgeS004G021082P06LogP1 q11EdgeS004G021082P06LogP0_exact hBridge19
theorem q11EdgeS004G021082P06LogP2_exact : (q11EdgeS004G021082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P06LogP2 := by
  have hBridge1 : q11EdgeS004G021082P06LogP2 = N3.frac (1696129483614367179929033816803376772081841) (69619174840844040212891684160195969531508353201) := rfl
  have hBridge2 : q11EdgeS004G021082P06LogP1 = N3.frac (1302355359959165361721) (263854457686134308396601) := rfl
  have hBridge3 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt4 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge8 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge10 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge9.trans hBridge8
  have hInt11 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69619174840844040212891684160195969531508353201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1302355359959165361721 : Int) * (1302355359959165361721 : Int) * (69619174840844040212891684160195969531508353201 : Int) = (1696129483614367179929033816803376772081841 : Int) * 263854457686134308396601 * 263854457686134308396601 := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogP1 * (q11EdgeS004G021082P06LogY ^ 2)) = N3.frac (1696129483614367179929033816803376772081841) (69619174840844040212891684160195969531508353201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69619174840844040212891684160195969531508353201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69619174840844040212891684160195969531508353201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1696129483614367179929033816803376772081841 : Int) * 69619174840844040212891684160195969531508353201 = (1696129483614367179929033816803376772081841 : Int) * 69619174840844040212891684160195969531508353201 := rfl
  have hBridge19 : (q11EdgeS004G021082P06LogP1 * (q11EdgeS004G021082P06LogY ^ 2)) = q11EdgeS004G021082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 1 q11EdgeS004G021082P06LogP1 q11EdgeS004G021082P06LogP2 q11EdgeS004G021082P06LogP1_exact hBridge19
theorem q11EdgeS004G021082P06LogP3_exact : (q11EdgeS004G021082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P06LogP3 := by
  have hBridge1 : q11EdgeS004G021082P06LogP3 = N3.frac (2208963324169942435850921869615244400421159342464047396980608361) (18369329622187070032623269752354204137008358453322516688953464295869801) := rfl
  have hBridge2 : q11EdgeS004G021082P06LogP2 = N3.frac (1696129483614367179929033816803376772081841) (69619174840844040212891684160195969531508353201) := rfl
  have hBridge3 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt4 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge8 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge10 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge9.trans hBridge8
  have hInt11 : (69619174840844040212891684160195969531508353201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18369329622187070032623269752354204137008358453322516688953464295869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1696129483614367179929033816803376772081841 : Int) * (1302355359959165361721 : Int) * (18369329622187070032623269752354204137008358453322516688953464295869801 : Int) = (2208963324169942435850921869615244400421159342464047396980608361 : Int) * 69619174840844040212891684160195969531508353201 * 263854457686134308396601 := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogP2 * (q11EdgeS004G021082P06LogY ^ 2)) = N3.frac (2208963324169942435850921869615244400421159342464047396980608361) (18369329622187070032623269752354204137008358453322516688953464295869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18369329622187070032623269752354204137008358453322516688953464295869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18369329622187070032623269752354204137008358453322516688953464295869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2208963324169942435850921869615244400421159342464047396980608361 : Int) * 18369329622187070032623269752354204137008358453322516688953464295869801 = (2208963324169942435850921869615244400421159342464047396980608361 : Int) * 18369329622187070032623269752354204137008358453322516688953464295869801 := rfl
  have hBridge19 : (q11EdgeS004G021082P06LogP2 * (q11EdgeS004G021082P06LogY ^ 2)) = q11EdgeS004G021082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 2 q11EdgeS004G021082P06LogP2 q11EdgeS004G021082P06LogP3 q11EdgeS004G021082P06LogP2_exact hBridge19
theorem q11EdgeS004G021082P06LogP4_exact : (q11EdgeS004G021082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P06LogP4 := by
  have hBridge1 : q11EdgeS004G021082P06LogP4 = N3.frac (2876855225185939863907847240542410126484054221076749457744402254991150300801201949281) (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401) := rfl
  have hBridge2 : q11EdgeS004G021082P06LogP3 = N3.frac (2208963324169942435850921869615244400421159342464047396980608361) (18369329622187070032623269752354204137008358453322516688953464295869801) := rfl
  have hBridge3 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt4 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge8 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge10 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge9.trans hBridge8
  have hInt11 : (18369329622187070032623269752354204137008358453322516688953464295869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2208963324169942435850921869615244400421159342464047396980608361 : Int) * (1302355359959165361721 : Int) * (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 : Int) = (2876855225185939863907847240542410126484054221076749457744402254991150300801201949281 : Int) * 18369329622187070032623269752354204137008358453322516688953464295869801 * 263854457686134308396601 := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogP3 * (q11EdgeS004G021082P06LogY ^ 2)) = N3.frac (2876855225185939863907847240542410126484054221076749457744402254991150300801201949281) (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2876855225185939863907847240542410126484054221076749457744402254991150300801201949281 : Int) * 4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 = (2876855225185939863907847240542410126484054221076749457744402254991150300801201949281 : Int) * 4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 := rfl
  have hBridge19 : (q11EdgeS004G021082P06LogP3 * (q11EdgeS004G021082P06LogY ^ 2)) = q11EdgeS004G021082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 3 q11EdgeS004G021082P06LogP3 q11EdgeS004G021082P06LogP4 q11EdgeS004G021082P06LogP3_exact hBridge19
theorem q11EdgeS004G021082P06LogP5_exact : (q11EdgeS004G021082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P06LogP5 := by
  have hBridge1 : q11EdgeS004G021082P06LogP5 = N3.frac (3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601) (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001) := rfl
  have hBridge2 : q11EdgeS004G021082P06LogP4 = N3.frac (2876855225185939863907847240542410126484054221076749457744402254991150300801201949281) (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401) := rfl
  have hBridge3 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt4 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge8 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge10 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge9.trans hBridge8
  have hInt11 : (4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2876855225185939863907847240542410126484054221076749457744402254991150300801201949281 : Int) * (1302355359959165361721 : Int) * (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 : Int) = (3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601 : Int) * 4846829505520011791907306366942461782474798657653169419365301480195313595758023060438966946401 * 263854457686134308396601 := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogP4 * (q11EdgeS004G021082P06LogY ^ 2)) = N3.frac (3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601) (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601 : Int) * 1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 = (3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601 : Int) * 1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 := rfl
  have hBridge19 : (q11EdgeS004G021082P06LogP4 * (q11EdgeS004G021082P06LogY ^ 2)) = q11EdgeS004G021082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 4 q11EdgeS004G021082P06LogP4 q11EdgeS004G021082P06LogP5 q11EdgeS004G021082P06LogP4_exact hBridge19
theorem q11EdgeS004G021082P06LogP6_exact : (q11EdgeS004G021082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P06LogP6 := by
  have hBridge1 : q11EdgeS004G021082P06LogP6 = N3.frac (4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321) (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601) := rfl
  have hBridge2 : q11EdgeS004G021082P06LogP5 = N3.frac (3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601) (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001) := rfl
  have hBridge3 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hInt4 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge8 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge10 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge9.trans hBridge8
  have hInt11 : (1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3746687822347440435896536454922293706087648348076086635491423624779709285494422108209219370672680660872601 : Int) * (1302355359959165361721 : Int) * (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 : Int) = (4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321 : Int) * 1278857570676137224673512215493147854766429819369945701275110832685108297968335809220966260697144425053877955417583001 * 263854457686134308396601 := rfl
  have hBridge15 : (q11EdgeS004G021082P06LogP5 * (q11EdgeS004G021082P06LogY ^ 2)) = N3.frac (4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321) (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321 : Int) * 337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 = (4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321 : Int) * 337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 := rfl
  have hBridge19 : (q11EdgeS004G021082P06LogP5 * (q11EdgeS004G021082P06LogY ^ 2)) = q11EdgeS004G021082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06LogY ^ 2) 5 q11EdgeS004G021082P06LogP5 q11EdgeS004G021082P06LogP6 q11EdgeS004G021082P06LogP5_exact hBridge19
def q11EdgeS004G021082P06LogPositive : QI := ⟨((37960886143 : Rat) / 68719476736), ((607374178291 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P06LogPositive_exact : logPos q11EdgeS004G021082P06LogArgument q11EdgeS004G021082P06LogK = q11EdgeS004G021082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P06LogArgument q11EdgeS004G021082P06LogK q11EdgeS004G021082P06LogDown q11EdgeS004G021082P06LogUp q11EdgeS004G021082P06LogY q11EdgeS004G021082P06LogH0 q11EdgeS004G021082P06LogP6 q11EdgeS004G021082P06LogPositive
    q11EdgeS004G021082P06LogDown_exact q11EdgeS004G021082P06LogUp_exact q11EdgeS004G021082P06LogY_exact q11EdgeS004G021082P06LogH0_exact q11EdgeS004G021082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P06LogDown = N3.frac (238789746005) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G021082P06LogUp = N3.frac (955158984021) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P06LogY = N3.frac (-36088160939) (513667652949) := rfl
  have hBridge7 : q11EdgeS004G021082P06LogH0 = N3.frac (493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292) (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385) := rfl
  have hBridge8 : q11EdgeS004G021082P06LogP6 = N3.frac (4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321) (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (238789746005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238789746004 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (513667652949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513667652948 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-36088160939 : Int) * 1 < (0 : Int) * 513667652949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36088160938 rfl
  have hBridge16 : q11EdgeS004G021082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082P06LogY) = N3.frac (36088160939) (513667652949) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-36088160939) (513667652949))
  have hInt18 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-36088160939 : Int) * (493172650051246852091134993472177463562424721012859301869889534848825598163823457264890744620241290684054846252766645292 : Int) * (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 : Int) = (-17797693965762522995882008339598654723809591604984241574443757171776267221679003813358765946106816135219252692672743769308822649188 : Int) * 513667652949 * 492360164710312831499302202964861924085075480457429094990917670583766694717809286550072010368400603645743012835769455385 := rfl
  have hBridge22 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0) = N3.frac (-17797693965762522995882008339598654723809591604984241574443757171776267221679003813358765946106816135219252692672743769308822649188) (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17797693965762522995882008339598654723809591604984241574443757171776267221679003813358765946106816135219252692672743769308822649188 : Int) * (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 : Int) = (-35595387931525045991764016679197309447619183209968483148887514343552534443358007626717531892213632270438505385345487538617645298376 : Int) * 1 * 252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) = N3.frac (-35595387931525045991764016679197309447619183209968483148887514343552534443358007626717531892213632270438505385345487538617645298376) (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173328042554937349436116902136152831459814096723450375464079800697588335287646926708581580655871808006247502330304668447514862291492990135847570613693349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36088160939 : Int) * (4879518967527922192000698714642114438411824603370949656993182908432324800080796432996834580350528394801395253797348669663106321 : Int) * (173328042554937349436116902136152831459814096723450375464079800697588335287646926708581580655871808006247502330304668447514862291492990135847570613693349 : Int) = (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419 : Int) * 513667652949 * 337432270768559365067345266053939043789788702067111863221612098906859825825740243420962178185553138370795391290125160758976671420267143779601 := rfl
  have hBridge32 : ((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) = N3.frac (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419) (173328042554937349436116902136152831459814096723450375464079800697588335287646926708581580655871808006247502330304668447514862291492990135847570613693349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (513667652949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-36088160939 : Int) * (-36088160939 : Int) * (263854457686134308396601 : Int) = (1302355359959165361721 : Int) * 513667652949 * 513667652949 := rfl
  have hBridge37 : (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) = N3.frac (1302355359959165361721) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082P06LogY ^ 2) = (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogY) := pow_two q11EdgeS004G021082P06LogY
  have hBridge39 : (q11EdgeS004G021082P06LogY ^ 2) = N3.frac (1302355359959165361721) (263854457686134308396601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 263854457686134308396601 - (1302355359959165361721 : Int) * 1) * (263854457686134308396601 : Int) = (262552102326175143034880 : Int) * 1 * 263854457686134308396601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2)) = N3.frac (262552102326175143034880) (263854457686134308396601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (173328042554937349436116902136152831459814096723450375464079800697588335287646926708581580655871808006247502330304668447514862291492990135847570613693349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (263854457686134308396601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (172472515203865745986799041474343314121701556872528490405803572993782733975716947526894481659089614572927355337399871598952924428273923427596466514821120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (262552102326175143034880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419 : Int) * 263854457686134308396601 * (172472515203865745986799041474343314121701556872528490405803572993782733975716947526894481659089614572927355337399871598952924428273923427596466514821120 : Int) = (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419 : Int) * 173328042554937349436116902136152831459814096723450375464079800697588335287646926708581580655871808006247502330304668447514862291492990135847570613693349 * (262552102326175143034880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))) = N3.frac (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419) (172472515203865745986799041474343314121701556872528490405803572993782733975716947526894481659089614572927355337399871598952924428273923427596466514821120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (172472515203865745986799041474343314121701556872528490405803572993782733975716947526894481659089614572927355337399871598952924428273923427596466514821120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419 : Int) * (86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 : Int) = (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419 : Int) * 1 * 172472515203865745986799041474343314121701556872528490405803572993782733975716947526894481659089614572927355337399871598952924428273923427596466514821120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2)))) = N3.frac (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419) (86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G021082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G021082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((955158984021 : Int) * 274877906944 - (238789746005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G021082P06LogUp - q11EdgeS004G021082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (955158984020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (238789746005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (955158984020 : Int) = (1 : Int) * 1099511627776 * (238789746005 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082P06LogUp - q11EdgeS004G021082P06LogDown) / q11EdgeS004G021082P06LogDown) = N3.frac (1) (955158984020) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6640191835348831220491763096762217593685509939592346880623437560260635258065102479785437543874950161057703180489895056559687590488546051962463960820613120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-35595387931525045991764016679197309447619183209968483148887514343552534443358007626717531892213632270438505385345487538617645298376 : Int) * 86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 - (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419 : Int) * 252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365) * (6640191835348831220491763096762217593685509939592346880623437560260635258065102479785437543874950161057703180489895056559687590488546051962463960820613120 : Int) = (-934564393453779923223821037167681355197385501376063616045760423921836094404739192607948823009878098813864985822560727704690132542487044001047658124582751 : Int) * 252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 * 86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) = N3.frac (-934564393453779923223821037167681355197385501376063616045760423921836094404739192607948823009878098813864985822560727704690132542487044001047658124582751) (6640191835348831220491763096762217593685509939592346880623437560260635258065102479785437543874950161057703180489895056559687590488546051962463960820613120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6640191835348831220491763096762217593685509939592346880623437560260635258065102479785437543874950161057703180489895056559687590488546051962463960820613120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (633258040938265916871239003826352843636084550818667114317268138910354162031660316446822885882849708657999342011441713005036124276022534557577510912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-934564393453779923223821037167681355197385501376063616045760423921836094404739192607948823009878098813864985822560727704690132542487044001047658124582751 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6640191835348831220491763096762217593685509939592346880623437560260635258065102479785437543874950161057703180489895056559687590488546051962463960820613120) * (633258040938265916871239003826352843636084550818667114317268138910354162031660316446822885882849708657999342011441713005036124276022534557577510912000000000000000000000 : Int) = (349814019736807920969833486792439168789719921253743746028388749675253754260442718544824377857822484134637381753916801513324461705476423034842663519900451813737027998929 : Int) * 6640191835348831220491763096762217593685509939592346880623437560260635258065102479785437543874950161057703180489895056559687590488546051962463960820613120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) + ((q11EdgeS004G021082P06LogK : Rat) * L2.lo)) = N3.frac (349814019736807920969833486792439168789719921253743746028388749675253754260442718544824377857822484134637381753916801513324461705476423034842663519900451813737027998929) (633258040938265916871239003826352843636084550818667114317268138910354162031660316446822885882849708657999342011441713005036124276022534557577510912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (442679455689922081366117539784147839579033995972823125374895837350709017204340165319029169591663344070513545365993003770645839365903070130830930721374208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-35595387931525045991764016679197309447619183209968483148887514343552534443358007626717531892213632270438505385345487538617645298376 : Int) * 86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 + (176092865805050771041190873614455061640661529847090673138836831625369837575236781877286896413250395745282082860789469682299727822916195419 : Int) * 252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365) * (442679455689922081366117539784147839579033995972823125374895837350709017204340165319029169591663344070513545365993003770645839365903070130830930721374208 : Int) = (-62304292896916853661499137289929400786856591686438063611344264797211514235511259043530815769697933108787823017441063617595304730943731322864195268699215 : Int) * 252909490212329448651805079328225853662636936246076120134569852320453776775492492093171682932874330909703626058565676942076919180365 * 86236257601932872993399520737171657060850778436264245202901786496891366987858473763447240829544807286463677668699935799476462214136961713798233257410560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) = N3.frac (-62304292896916853661499137289929400786856591686438063611344264797211514235511259043530815769697933108787823017441063617595304730943731322864195268699215) (442679455689922081366117539784147839579033995972823125374895837350709017204340165319029169591663344070513545365993003770645839365903070130830930721374208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (442679455689922081366117539784147839579033995972823125374895837350709017204340165319029169591663344070513545365993003770645839365903070130830930721374208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (955158984020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2213397278449610406830587698920739197895169979864115626874479186753545086021700826595145847958316720352567726829965018853229196829515350654154653606871040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62304292896916853661499137289929400786856591686438063611344264797211514235511259043530815769697933108787823017441063617595304730943731322864195268699215 : Int) * 955158984020 + (1 : Int) * 442679455689922081366117539784147839579033995972823125374895837350709017204340165319029169591663344070513545365993003770645839365903070130830930721374208) * (2213397278449610406830587698920739197895169979864115626874479186753545086021700826595145847958316720352567726829965018853229196829515350654154653606871040 : Int) = (-311521464482266960596967714016714280505842604957667208812351118238207875956769311360309173061111082155971164976197192214964997333365437085369290369430923 : Int) * 442679455689922081366117539784147839579033995972823125374895837350709017204340165319029169591663344070513545365993003770645839365903070130830930721374208 * 955158984020 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) + ((q11EdgeS004G021082P06LogUp - q11EdgeS004G021082P06LogDown) / q11EdgeS004G021082P06LogDown)) = N3.frac (-311521464482266960596967714016714280505842604957667208812351118238207875956769311360309173061111082155971164976197192214964997333365437085369290369430923) (2213397278449610406830587698920739197895169979864115626874479186753545086021700826595145847958316720352567726829965018853229196829515350654154653606871040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2213397278449610406830587698920739197895169979864115626874479186753545086021700826595145847958316720352567726829965018853229196829515350654154653606871040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (211086013646088638957079667942117614545361516939555704772422712970118054010553438815607628627616569552666447337147237668345374758674178185859170304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-311521464482266960596967714016714280505842604957667208812351118238207875956769311360309173061111082155971164976197192214964997333365437085369290369430923 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2213397278449610406830587698920739197895169979864115626874479186753545086021700826595145847958316720352567726829965018853229196829515350654154653606871040) * (211086013646088638957079667942117614545361516939555704772422712970118054010553438815607628627616569552666447337147237668345374758674178185859170304000000000000000000000 : Int) = (116604673245824498075745877247542517453156884863709774956926669913660482396730885076391207613978406463157405870367518801918346128326959145969749515444752046660539076197 : Int) * 2213397278449610406830587698920739197895169979864115626874479186753545086021700826595145847958316720352567726829965018853229196829515350654154653606871040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) + ((q11EdgeS004G021082P06LogUp - q11EdgeS004G021082P06LogDown) / q11EdgeS004G021082P06LogDown)) + ((q11EdgeS004G021082P06LogK : Rat) * L2.hi)) = N3.frac (116604673245824498075745877247542517453156884863709774956926669913660482396730885076391207613978406463157405870367518801918346128326959145969749515444752046660539076197) (211086013646088638957079667942117614545361516939555704772422712970118054010553438815607628627616569552666447337147237668345374758674178185859170304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (633258040938265916871239003826352843636084550818667114317268138910354162031660316446822885882849708657999342011441713005036124276022534557577510912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (607374178288 : Int) * 633258040938265916871239003826352843636084550818667114317268138910354162031660316446822885882849708657999342011441713005036124276022534557577510912000000000000000000000 ≤ (349814019736807920969833486792439168789719921253743746028388749675253754260442718544824377857822484134637381753916801513324461705476423034842663519900451813737027998929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535542492486275805341841282026362313658808679794753262324247873713975171399371557132254197774532783503696764949939855121923156750114616772846064543851212706912774651904 rfl
  have hInt115 : (349814019736807920969833486792439168789719921253743746028388749675253754260442718544824377857822484134637381753916801513324461705476423034842663519900451813737027998929 : Int) * 1099511627776 < ((607374178288 : Int)+1) * 633258040938265916871239003826352843636084550818667114317268138910354162031660316446822885882849708657999342011441713005036124276022534557577510912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97715548451990111529397721799990529977275871023913851993020265196378990632288759314568688108316925154302577061501857883112967525907917784731446368148787293087225348095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) + ((q11EdgeS004G021082P06LogK : Rat) * L2.lo))) = N3.frac (607374178288) 1099511627776 := root129_rdn_cert (607374178288 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (211086013646088638957079667942117614545361516939555704772422712970118054010553438815607628627616569552666447337147237668345374758674178185859170304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((607374178291 : Int)-1) * 211086013646088638957079667942117614545361516939555704772422712970118054010553438815607628627616569552666447337147237668345374758674178185859170304000000000000000000000 < (116604673245824498075745877247542517453156884863709774956926669913660482396730885076391207613978406463157405870367518801918346128326959145969749515444752046660539076197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277315420783343356814443665513024248388789101006380277903999681235382592608526665668408381341971183926569700918525022726208652193618728477075260436824575018765647871 rfl
  have hInt119 : (116604673245824498075745877247542517453156884863709774956926669913660482396730885076391207613978406463157405870367518801918346128326959145969749515444752046660539076197 : Int) * 1099511627776 ≤ (607374178291 : Int) * 211086013646088638957079667942117614545361516939555704772422712970118054010553438815607628627616569552666447337147237668345374758674178185859170304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210808698225305295600265224276604590296972727838549324494518713288882671417944912149939220246274598368739877636228712645619166106480559457382095043563175424981234352128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) + ((q11EdgeS004G021082P06LogUp - q11EdgeS004G021082P06LogDown) / q11EdgeS004G021082P06LogDown)) + ((q11EdgeS004G021082P06LogK : Rat) * L2.hi))) = N3.frac (607374178291) 1099511627776 := root129_rup_cert (607374178291 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082P06LogPositive.lo = N3.frac (37960886143) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G021082P06LogPositive.hi = N3.frac (607374178291) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (607374178288 : Int) * 68719476736 = (37960886143 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) + ((q11EdgeS004G021082P06LogK : Rat) * L2.lo))) = q11EdgeS004G021082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (607374178291 : Int) * 1099511627776 = (607374178291 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082P06LogY * q11EdgeS004G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P06LogY) * q11EdgeS004G021082P06LogP6) / ((1 : Rat) - (q11EdgeS004G021082P06LogY ^ 2))))) + ((q11EdgeS004G021082P06LogUp - q11EdgeS004G021082P06LogDown) / q11EdgeS004G021082P06LogDown)) + ((q11EdgeS004G021082P06LogK : Rat) * L2.hi))) = q11EdgeS004G021082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082P06LogValue : QI := ⟨((37960886143 : Rat) / 68719476736), ((607374178291 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P06LogValue_exact : logI q11EdgeS004G021082P06LogArgument = q11EdgeS004G021082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P06LogArgument q11EdgeS004G021082P06LogK q11EdgeS004G021082P06LogPositive q11EdgeS004G021082P06LogValue q11EdgeS004G021082P06LogK_exact q11EdgeS004G021082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P06LogArgument = N3.frac (3634669929620938656900504201210525912449521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (3634669929620938656900504201210525912449521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634669929620938656900504201210525912449520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P06LogPositive.lo = N3.frac (37960886143) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G021082P06LogPositive.hi = N3.frac (607374178291) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082P06LogValue.lo = N3.frac (37960886143) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G021082P06LogValue.hi = N3.frac (607374178291) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37960886143 : Int) * 68719476736 = (37960886143 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G021082P06LogPositive.lo = q11EdgeS004G021082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (607374178291 : Int) * 1099511627776 = (607374178291 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082P06LogPositive.hi = q11EdgeS004G021082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P06AtanMagnitude : Rat := ((1532134587397302947289 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082P06AtanReduced : Rat := ((1134563147525000000000 : Rat) / 1532134587397302947289)
def q11EdgeS004G021082P06AtanRatio : Rat := ((-58151172091908841867 : Rat) / 9532227792164211789156)
def q11EdgeS004G021082P06AtanDown : Rat := ((-6707549513 : Rat) / 1099511627776)
def q11EdgeS004G021082P06AtanUp : Rat := ((-838443689 : Rat) / 137438953472)
def q11EdgeS004G021082P06AtanIndex : Nat := 3
theorem q11EdgeS004G021082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P06AtanArgument = q11EdgeS004G021082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P06AtanArgument = N3.frac (1532134587397302947289) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (1532134587397302947289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1532134587397302947289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P06AtanMagnitude = N3.frac (1532134587397302947289) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1532134587397302947289 : Int) * 1134563147525000000000 = (1532134587397302947289 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082P06AtanArgument = q11EdgeS004G021082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P06AtanMagnitude = q11EdgeS004G021082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P06AtanMagnitude = N3.frac (1532134587397302947289) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (1532134587397302947289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397571439872302947288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1532134587397302947289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1532134587397302947289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (1532134587397302947289 : Int) = (1134563147525000000000 : Int) * 1 * (1532134587397302947289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P06AtanMagnitude) = N3.frac (1134563147525000000000) (1532134587397302947289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P06AtanReduced = N3.frac (1134563147525000000000) (1532134587397302947289) := rfl
  have hInt14 : (1532134587397302947289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1532134587397302947289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 1532134587397302947289 = (1134563147525000000000 : Int) * 1532134587397302947289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P06AtanMagnitude) = q11EdgeS004G021082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P06AtanIndex_exact : atIdx q11EdgeS004G021082P06AtanReduced = q11EdgeS004G021082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P06AtanReduced = N3.frac (1134563147525000000000) (1532134587397302947289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1532134587397302947289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532134587397302947288 rfl
  have hInt12 : (1 : Int) * 1532134587397302947289 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7544370592802697052711 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1532134587397302947289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532134587397302947288 rfl
  have hInt24 : (3 : Int) * 1532134587397302947289 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4480101418008091158133 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1532134587397302947289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532134587397302947288 rfl
  have hInt36 : (5 : Int) * 1532134587397302947289 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1415832243213485263555 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G021082P06AtanIndex]
theorem q11EdgeS004G021082P06AtanRatio_exact : (q11EdgeS004G021082P06AtanReduced - (q11EdgeS004G021082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P06AtanReduced * ((q11EdgeS004G021082P06AtanIndex : Rat) / 4)) = q11EdgeS004G021082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P06AtanReduced = N3.frac (1134563147525000000000) (1532134587397302947289) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G021082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G021082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1532134587397302947289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6128538349589211789156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 4 - (3 : Int) * 1532134587397302947289) * (6128538349589211789156 : Int) = (-58151172091908841867 : Int) * 1532134587397302947289 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082P06AtanReduced - ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-58151172091908841867) (6128538349589211789156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1532134587397302947289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510711529132434315763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (3 : Int) * (510711529132434315763 : Int) = (283640786881250000000 : Int) * 1532134587397302947289 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082P06AtanReduced * ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (283640786881250000000) (510711529132434315763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (510711529132434315763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (510711529132434315763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 510711529132434315763 + (283640786881250000000 : Int) * 1) * (510711529132434315763 : Int) = (794352316013684315763 : Int) * 1 * 510711529132434315763 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P06AtanReduced * ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (794352316013684315763) (510711529132434315763) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6128538349589211789156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (510711529132434315763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9532227792164211789156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (794352316013684315763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-58151172091908841867 : Int) * 510711529132434315763 * (9532227792164211789156 : Int) = (-58151172091908841867 : Int) * 6128538349589211789156 * (794352316013684315763 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P06AtanReduced - ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P06AtanReduced * ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-58151172091908841867) (9532227792164211789156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P06AtanRatio = N3.frac (-58151172091908841867) (9532227792164211789156) := rfl
  have hInt35 : (9532227792164211789156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9532227792164211789156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-58151172091908841867 : Int) * 9532227792164211789156 = (-58151172091908841867 : Int) * 9532227792164211789156 := rfl
  have hBridge38 : ((q11EdgeS004G021082P06AtanReduced - ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P06AtanReduced * ((q11EdgeS004G021082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P06AtanDown_exact : rdn q11EdgeS004G021082P06AtanRatio = q11EdgeS004G021082P06AtanDown := by
  have hBridge1 : q11EdgeS004G021082P06AtanRatio = N3.frac (-58151172091908841867) (9532227792164211789156) := rfl
  have hInt2 : 0 < (9532227792164211789156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6707549513 : Int) * 9532227792164211789156 ≤ (-58151172091908841867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279130202190037583236 rfl
  have hInt4 : (-58151172091908841867 : Int) * 1099511627776 < ((-6707549513 : Int)+1) * 9532227792164211789156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8253097589974174205919 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P06AtanRatio) = N3.frac (-6707549513) 1099511627776 := root129_rdn_cert (-6707549513 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6707549513 : Int) * 1099511627776 = (-6707549513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P06AtanRatio) = q11EdgeS004G021082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P06AtanUp_exact : rup q11EdgeS004G021082P06AtanRatio = q11EdgeS004G021082P06AtanUp := by
  have hBridge1 : q11EdgeS004G021082P06AtanRatio = N3.frac (-58151172091908841867) (9532227792164211789156) := rfl
  have hInt2 : 0 < (9532227792164211789156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6707549512 : Int)-1) * 9532227792164211789156 < (-58151172091908841867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279130202190037583235 rfl
  have hInt4 : (-58151172091908841867 : Int) * 1099511627776 ≤ (-6707549512 : Int) * 9532227792164211789156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8253097589974174205920 rfl
  have hBridge5 : (rup q11EdgeS004G021082P06AtanRatio) = N3.frac (-6707549512) 1099511627776 := root129_rup_cert (-6707549512 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P06AtanUp = N3.frac (-838443689) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6707549512 : Int) * 137438953472 = (-838443689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P06AtanRatio) = q11EdgeS004G021082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P06AtanH0 : Rat := ((1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G021082P06AtanH1 : Rat := ((352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G021082P06AtanH2 : Rat := ((174913209748007698161519157791843156497754579012121087079646082645398765859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G021082P06AtanH3 : Rat := ((144684474112582348541656457586776293625216614539679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G021082P06AtanH4 : Rat := ((13297779094776696802933415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P06AtanP1 : Rat := ((44991220469346537169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082P06AtanP2 : Rat := ((2024209919321346840303484312531498534561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082P06AtanP3 : Rat := ((91071674756424882525013935509293414629884943854603417597809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082P06AtanP4 : Rat := ((4097425797478933484266507623147343716919922658162332552942997306304490511462721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082P06AtanP5 : Rat := ((184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082P06AtanP6 : Rat := ((8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082P06AtanH6_exact : hsum (-q11EdgeS004G021082P06AtanDown ^ 2) 6 0 = q11EdgeS004G021082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge8 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (-44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P06AtanH5_exact : hsum (-q11EdgeS004G021082P06AtanDown ^ 2) 5 1 = q11EdgeS004G021082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge8 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (-44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-44991220469346537169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH6)) = q11EdgeS004G021082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P06AtanDown ^ 2) 5 0 q11EdgeS004G021082P06AtanH6 q11EdgeS004G021082P06AtanH5 q11EdgeS004G021082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84d6f704c6d99187 : q11EdgeS004G021082P06AtanH4 = N3.frac (13297779094776696802933415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanH4_exact : hsum (-q11EdgeS004G021082P06AtanDown ^ 2) 4 2 = q11EdgeS004G021082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge8 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (-44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P06AtanH4 = N3.frac (13297779094776696802933415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84d6f704c6d99187
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-44991220469346537169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-44991220469346537169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH5) = N3.frac (-44991220469346537169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-44991220469346537169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297779094776696802933415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH5)) = N3.frac (13297779094776696802933415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297779094776696802933415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297779094776696802933415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH5)) = q11EdgeS004G021082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P06AtanDown ^ 2) 4 1 q11EdgeS004G021082P06AtanH5 q11EdgeS004G021082P06AtanH4 q11EdgeS004G021082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_833086bd608d607e : q11EdgeS004G021082P06AtanH3 = N3.frac (144684474112582348541656457586776293625216614539679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanH3_exact : hsum (-q11EdgeS004G021082P06AtanDown ^ 2) 3 3 = q11EdgeS004G021082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge8 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (-44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P06AtanH3 = N3.frac (144684474112582348541656457586776293625216614539679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_833086bd608d607e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P06AtanH4 = N3.frac (13297779094776696802933415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84d6f704c6d99187
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-44991220469346537169 : Int) * (13297779094776696802933415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-598283311005765786905836019389331531529602135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH4) = N3.frac (-598283311005765786905836019389331531529602135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-598283311005765786905836019389331531529602135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684474112582348541656457586776293625216614539679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH4)) = N3.frac (144684474112582348541656457586776293625216614539679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684474112582348541656457586776293625216614539679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684474112582348541656457586776293625216614539679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH4)) = q11EdgeS004G021082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P06AtanDown ^ 2) 3 2 q11EdgeS004G021082P06AtanH4 q11EdgeS004G021082P06AtanH3 q11EdgeS004G021082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e26b7caae2ac033 : q11EdgeS004G021082P06AtanH2 = N3.frac (174913209748007698161519157791843156497754579012121087079646082645398765859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanH2_exact : hsum (-q11EdgeS004G021082P06AtanDown ^ 2) 2 4 = q11EdgeS004G021082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge8 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (-44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P06AtanH2 = N3.frac (174913209748007698161519157791843156497754579012121087079646082645398765859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e26b7caae2ac033
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P06AtanH3 = N3.frac (144684474112582348541656457586776293625216614539679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_833086bd608d607e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-44991220469346537169 : Int) * (144684474112582348541656457586776293625216614539679 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-929933010470093445458956341155313833265355713037954878586256514118393 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH3) = N3.frac (-929933010470093445458956341155313833265355713037954878586256514118393) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-929933010470093445458956341155313833265355713037954878586256514118393 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174913209748007698161519157791843156497754579012121087079646082645398765859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH3)) = N3.frac (174913209748007698161519157791843156497754579012121087079646082645398765859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174913209748007698161519157791843156497754579012121087079646082645398765859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174913209748007698161519157791843156497754579012121087079646082645398765859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH3)) = q11EdgeS004G021082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P06AtanDown ^ 2) 2 3 q11EdgeS004G021082P06AtanH3 q11EdgeS004G021082P06AtanH2 q11EdgeS004G021082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_daec4d5a9a2698ba : q11EdgeS004G021082P06AtanH1 = N3.frac (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanH1_exact : hsum (-q11EdgeS004G021082P06AtanDown ^ 2) 1 5 = q11EdgeS004G021082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge8 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (-44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P06AtanH1 = N3.frac (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daec4d5a9a2698ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P06AtanH2 = N3.frac (174913209748007698161519157791843156497754579012121087079646082645398765859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e26b7caae2ac033
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-44991220469346537169 : Int) * (174913209748007698161519157791843156497754579012121087079646082645398765859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-7869558782773668210020892191291114017539795786533375878791951524993113654184655687067871713171 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH2) = N3.frac (-7869558782773668210020892191291114017539795786533375878791951524993113654184655687067871713171) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-7869558782773668210020892191291114017539795786533375878791951524993113654184655687067871713171 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH2)) = N3.frac (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH2)) = q11EdgeS004G021082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P06AtanDown ^ 2) 1 4 q11EdgeS004G021082P06AtanH2 q11EdgeS004G021082P06AtanH1 q11EdgeS004G021082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_473a7be70642dbb2 : q11EdgeS004G021082P06AtanH0 = N3.frac (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanH0_exact : hsum (-q11EdgeS004G021082P06AtanDown ^ 2) 0 6 = q11EdgeS004G021082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge8 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (-44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P06AtanH0 = N3.frac (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_473a7be70642dbb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P06AtanH1 = N3.frac (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daec4d5a9a2698ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-44991220469346537169 : Int) * (352429991368167389926968560625784807795428706393061173665383073339141261640151506098101676472821869 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-15856255441655116080179951483969687695426187115398322031237930306307919713122334343121956868221561385982682156924548861 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH1) = N3.frac (-15856255441655116080179951483969687695426187115398322031237930306307919713122334343121956868221561385982682156924548861) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-15856255441655116080179951483969687695426187115398322031237930306307919713122334343121956868221561385982682156924548861 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH1)) = N3.frac (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P06AtanDown ^ 2)) * q11EdgeS004G021082P06AtanH1)) = q11EdgeS004G021082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P06AtanDown ^ 2) 0 5 q11EdgeS004G021082P06AtanH1 q11EdgeS004G021082P06AtanH0 q11EdgeS004G021082P06AtanH1_exact hBridge33
theorem q11EdgeS004G021082P06AtanP0_exact : (q11EdgeS004G021082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_385fc735854d8535 : q11EdgeS004G021082P06AtanP1 = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanP1_exact : (q11EdgeS004G021082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P06AtanP1 = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_385fc735854d8535
  have hBridge2 : q11EdgeS004G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge10 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (44991220469346537169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06AtanP0 * (q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44991220469346537169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (44991220469346537169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P06AtanP0 * (q11EdgeS004G021082P06AtanDown ^ 2)) = q11EdgeS004G021082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06AtanDown ^ 2) 0 q11EdgeS004G021082P06AtanP0 q11EdgeS004G021082P06AtanP1 q11EdgeS004G021082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1df15dcfab5e2932 : q11EdgeS004G021082P06AtanP2 = N3.frac (2024209919321346840303484312531498534561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanP2_exact : (q11EdgeS004G021082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P06AtanP2 = N3.frac (2024209919321346840303484312531498534561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1df15dcfab5e2932
  have hBridge2 : q11EdgeS004G021082P06AtanP1 = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_385fc735854d8535
  have hBridge3 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge10 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44991220469346537169 : Int) * (44991220469346537169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2024209919321346840303484312531498534561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06AtanP1 * (q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (2024209919321346840303484312531498534561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2024209919321346840303484312531498534561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2024209919321346840303484312531498534561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P06AtanP1 * (q11EdgeS004G021082P06AtanDown ^ 2)) = q11EdgeS004G021082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06AtanDown ^ 2) 1 q11EdgeS004G021082P06AtanP1 q11EdgeS004G021082P06AtanP2 q11EdgeS004G021082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ebfe3b9c3eb24e3d : q11EdgeS004G021082P06AtanP3 = N3.frac (91071674756424882525013935509293414629884943854603417597809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanP3_exact : (q11EdgeS004G021082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P06AtanP3 = N3.frac (91071674756424882525013935509293414629884943854603417597809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebfe3b9c3eb24e3d
  have hBridge2 : q11EdgeS004G021082P06AtanP2 = N3.frac (2024209919321346840303484312531498534561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1df15dcfab5e2932
  have hBridge3 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge10 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2024209919321346840303484312531498534561 : Int) * (44991220469346537169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (91071674756424882525013935509293414629884943854603417597809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06AtanP2 * (q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (91071674756424882525013935509293414629884943854603417597809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91071674756424882525013935509293414629884943854603417597809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (91071674756424882525013935509293414629884943854603417597809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P06AtanP2 * (q11EdgeS004G021082P06AtanDown ^ 2)) = q11EdgeS004G021082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06AtanDown ^ 2) 2 q11EdgeS004G021082P06AtanP2 q11EdgeS004G021082P06AtanP3 q11EdgeS004G021082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cee61e15e679dfeb : q11EdgeS004G021082P06AtanP4 = N3.frac (4097425797478933484266507623147343716919922658162332552942997306304490511462721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanP4_exact : (q11EdgeS004G021082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P06AtanP4 = N3.frac (4097425797478933484266507623147343716919922658162332552942997306304490511462721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cee61e15e679dfeb
  have hBridge2 : q11EdgeS004G021082P06AtanP3 = N3.frac (91071674756424882525013935509293414629884943854603417597809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebfe3b9c3eb24e3d
  have hBridge3 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge10 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91071674756424882525013935509293414629884943854603417597809 : Int) * (44991220469346537169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4097425797478933484266507623147343716919922658162332552942997306304490511462721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06AtanP3 * (q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (4097425797478933484266507623147343716919922658162332552942997306304490511462721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4097425797478933484266507623147343716919922658162332552942997306304490511462721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4097425797478933484266507623147343716919922658162332552942997306304490511462721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P06AtanP3 * (q11EdgeS004G021082P06AtanDown ^ 2)) = q11EdgeS004G021082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06AtanDown ^ 2) 3 q11EdgeS004G021082P06AtanP3 q11EdgeS004G021082P06AtanP4 q11EdgeS004G021082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_04f441a3bf26733f : q11EdgeS004G021082P06AtanP5 = N3.frac (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanP5_exact : (q11EdgeS004G021082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P06AtanP5 = N3.frac (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04f441a3bf26733f
  have hBridge2 : q11EdgeS004G021082P06AtanP4 = N3.frac (4097425797478933484266507623147343716919922658162332552942997306304490511462721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cee61e15e679dfeb
  have hBridge3 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge10 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4097425797478933484266507623147343716919922658162332552942997306304490511462721 : Int) * (44991220469346537169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06AtanP4 * (q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P06AtanP4 * (q11EdgeS004G021082P06AtanDown ^ 2)) = q11EdgeS004G021082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06AtanDown ^ 2) 4 q11EdgeS004G021082P06AtanP4 q11EdgeS004G021082P06AtanP5 q11EdgeS004G021082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e449de96b421cad5 : q11EdgeS004G021082P06AtanP6 = N3.frac (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanP6_exact : (q11EdgeS004G021082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P06AtanP6 = N3.frac (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e449de96b421cad5
  have hBridge2 : q11EdgeS004G021082P06AtanP5 = N3.frac (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04f441a3bf26733f
  have hBridge3 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6707549513 : Int) * (-6707549513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44991220469346537169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P06AtanDown ^ 2) = (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanDown) := pow_two q11EdgeS004G021082P06AtanDown
  have hBridge10 : (q11EdgeS004G021082P06AtanDown ^ 2) = N3.frac (44991220469346537169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184348187411162751109666704172468330432908565293341393678412536062951865150839236179465802384376849 : Int) * (44991220469346537169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P06AtanP5 * (q11EdgeS004G021082P06AtanDown ^ 2)) = N3.frac (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P06AtanP5 * (q11EdgeS004G021082P06AtanDown ^ 2)) = q11EdgeS004G021082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P06AtanDown ^ 2) 5 q11EdgeS004G021082P06AtanP5 q11EdgeS004G021082P06AtanP6 q11EdgeS004G021082P06AtanP5_exact hBridge19
def q11EdgeS004G021082P06AtanSeries : QI := ⟨((-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431 : Rat) / (6435 * 2 ^ 520)), ((-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G021082P06AtanShifted : QI := ⟨((1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G021082P06AtanPositive : QI := ⟨((1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G021082P06AtanValue : QI := ⟨((513139670439 : Rat) / 549755813888), ((64142458805 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_3f871d832500be5f : q11EdgeS004G021082P06AtanSeries.lo = N3.frac (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbd3d0685e31da9e : q11EdgeS004G021082P06AtanSeries.hi = N3.frac (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanSeries_exact : atser q11EdgeS004G021082P06AtanRatio = q11EdgeS004G021082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P06AtanRatio q11EdgeS004G021082P06AtanDown q11EdgeS004G021082P06AtanUp q11EdgeS004G021082P06AtanH0 q11EdgeS004G021082P06AtanP6 q11EdgeS004G021082P06AtanSeries
    q11EdgeS004G021082P06AtanDown_exact q11EdgeS004G021082P06AtanUp_exact q11EdgeS004G021082P06AtanH0_exact q11EdgeS004G021082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P06AtanDown = N3.frac (-6707549513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P06AtanUp = N3.frac (-838443689) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G021082P06AtanH0 = N3.frac (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_473a7be70642dbb2
  have hBridge7 : q11EdgeS004G021082P06AtanP6 = N3.frac (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e449de96b421cad5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6707549513 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6707549512 rfl
  have hBridge11 : q11EdgeS004G021082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-6707549513 : Int) * (1278197833397578096763599810190006908105508941263350240529145143557314264978623269007331327916800004999386087444353084672259 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-8573575254923580098326150782966873273929742251588130510609700369974178385645317463440593241997975178052029716136345947693458620059867 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanH0) = N3.frac (-8573575254923580098326150782966873273929742251588130510609700369974178385645317463440593241997975178052029716136345947693458620059867) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082P06AtanDown) = N3.frac (6707549513) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6707549513) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6707549513 : Int) * (8294049942940037185791334863299920362624819137001580979321787477057512204597531760458548752601239149629117584081600481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (55632750655565124213756558681947302401262889004108034778079918662026614660939730520865771342197199141291321781726275858592115753 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082P06AtanDown) * q11EdgeS004G021082P06AtanP6) = N3.frac (55632750655565124213756558681947302401262889004108034778079918662026614660939730520865771342197199141291321781726275858592115753) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (55632750655565124213756558681947302401262889004108034778079918662026614660939730520865771342197199141291321781726275858592115753 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (55632750655565124213756558681947302401262889004108034778079918662026614660939730520865771342197199141291321781726275858592115753 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082P06AtanDown) * q11EdgeS004G021082P06AtanP6) / (13 : Rat)) = N3.frac (55632750655565124213756558681947302401262889004108034778079918662026614660939730520865771342197199141291321781726275858592115753) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-8573575254923580098326150782966873273929742251588130510609700369974178385645317463440593241997975178052029716136345947693458620059867 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (55632750655565124213756558681947302401262889004108034778079918662026614660939730520865771342197199141291321781726275858592115753 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanH0) - (((-q11EdgeS004G021082P06AtanDown) * q11EdgeS004G021082P06AtanP6) / (13 : Rat))) = N3.frac (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-8573575254923580098326150782966873273929742251588130510609700369974178385645317463440593241997975178052029716136345947693458620059867 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (55632750655565124213756558681947302401262889004108034778079918662026614660939730520865771342197199141291321781726275858592115753 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-134742614397120500367948193836179543410756044299068467817089040636448740262490757741455787147752852599925389997730740158136069461049007630640814800107213003961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanH0) + (((-q11EdgeS004G021082P06AtanDown) * q11EdgeS004G021082P06AtanP6) / (13 : Rat))) = N3.frac (-134742614397120500367948193836179543410756044299068467817089040636448740262490757741455787147752852599925389997730740158136069461049007630640814800107213003961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-838443689 : Int) * 1099511627776 - (-6707549513 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G021082P06AtanUp - q11EdgeS004G021082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-134742614397120500367948193836179543410756044299068467817089040636448740262490757741455787147752852599925389997730740158136069461049007630640814800107213003961 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanH0) + (((-q11EdgeS004G021082P06AtanDown) * q11EdgeS004G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P06AtanUp - q11EdgeS004G021082P06AtanDown)) = N3.frac (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082P06AtanSeries.lo = N3.frac (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f871d832500be5f
  have hBridge53 : q11EdgeS004G021082P06AtanSeries.hi = N3.frac (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd3d0685e31da9e
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanH0) - (((-q11EdgeS004G021082P06AtanDown) * q11EdgeS004G021082P06AtanP6) / (13 : Rat))) = q11EdgeS004G021082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082P06AtanDown * q11EdgeS004G021082P06AtanH0) + (((-q11EdgeS004G021082P06AtanDown) * q11EdgeS004G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P06AtanUp - q11EdgeS004G021082P06AtanDown)) = q11EdgeS004G021082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ad808d8e005ccd44 : q11EdgeS004G021082P06AtanShifted.lo = N3.frac (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22a8eb1ee9d844fb : q11EdgeS004G021082P06AtanShifted.hi = N3.frac (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanShifted_exact : atanS q11EdgeS004G021082P06AtanReduced = q11EdgeS004G021082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P06AtanReduced q11EdgeS004G021082P06AtanRatio q11EdgeS004G021082P06AtanIndex q11EdgeS004G021082P06AtanSeries q11EdgeS004G021082P06AtanShifted
    q11EdgeS004G021082P06AtanIndex_exact q11EdgeS004G021082P06AtanRatio_exact q11EdgeS004G021082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P06AtanSeries.lo = N3.frac (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f871d832500be5f
  have hBridge9 : q11EdgeS004G021082P06AtanSeries.hi = N3.frac (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd3d0685e31da9e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-134742614397120500367948193891255966559765517270687460912216870013699000376557712171754906623159201114255723213387853786911296610927416194549827900113407599431 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G021082P06AtanSeries.lo) = N3.frac (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-134742614377032048446664783827238965237037019121576238769039951280670065227301490602150595382278682826711819163317253856369817842716799907144594684161235721401 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G021082P06AtanSeries.hi) = N3.frac (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P06AtanShifted.lo = N3.frac (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad808d8e005ccd44
  have hBridge21 : q11EdgeS004G021082P06AtanShifted.hi = N3.frac (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22a8eb1ee9d844fb
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G021082P06AtanSeries.lo) = q11EdgeS004G021082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G021082P06AtanSeries.hi) = q11EdgeS004G021082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87f83756d81338c8 : q11EdgeS004G021082P06AtanPositive.lo = N3.frac (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38b487ec7b7f3bf9 : q11EdgeS004G021082P06AtanPositive.hi = N3.frac (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P06AtanPositive_exact : atanP q11EdgeS004G021082P06AtanMagnitude = q11EdgeS004G021082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P06AtanMagnitude q11EdgeS004G021082P06AtanReduced q11EdgeS004G021082P06AtanShifted q11EdgeS004G021082P06AtanPositive
    q11EdgeS004G021082P06AtanReduced_exact q11EdgeS004G021082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P06AtanMagnitude = N3.frac (1532134587397302947289) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (1532134587397302947289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397571439872302947288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P06AtanShifted.lo = N3.frac (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad808d8e005ccd44
  have hBridge24 : q11EdgeS004G021082P06AtanShifted.hi = N3.frac (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22a8eb1ee9d844fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1342637960478852639757066536497147703063337293357608800624682845576936401498256518719891151428661505463354343716516617314522092856714635882930342337295252352517773882866555543 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P06AtanShifted.hi) = N3.frac (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1342637960476936855689591132088169504241250695536358304254391962816770231349027191732669071538080138291566295955181355973314499925910125199094390225827770722240430425069823337 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P06AtanShifted.lo) = N3.frac (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P06AtanPositive.lo = N3.frac (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87f83756d81338c8
  have hBridge46 : q11EdgeS004G021082P06AtanPositive.hi = N3.frac (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38b487ec7b7f3bf9
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P06AtanShifted.hi) = q11EdgeS004G021082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P06AtanShifted.lo) = q11EdgeS004G021082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P06AtanValue_exact : atanI q11EdgeS004G021082P06AtanArgument = q11EdgeS004G021082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P06AtanArgument q11EdgeS004G021082P06AtanMagnitude q11EdgeS004G021082P06AtanPositive q11EdgeS004G021082P06AtanValue
    q11EdgeS004G021082P06AtanMagnitude_exact q11EdgeS004G021082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P06AtanArgument = N3.frac (1532134587397302947289) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (1532134587397302947289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1532134587397302947289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P06AtanPositive.lo = N3.frac (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87f83756d81338c8
  have hBridge10 : q11EdgeS004G021082P06AtanPositive.hi = N3.frac (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38b487ec7b7f3bf9
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1026279340878 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1316531369037519992283292069161288954629573643754489878002626890133542026633300083902844366697550051244176691246475686347694430498911110139267224252052155220431235604138688512 rfl
  have hInt13 : (1966129607872646921667643267483623505069438822918380707645000343947723191956700860224195412528465259034742345711748110458367795066104234889513053659649739667980071793154303337 : Int) * 1099511627776 < ((1026279340878 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 789895487143647301070195500747271099821835512874222314029871105236320071353107992164539937714169273882418889989609219346736874088366140290549683251711300779568764395861311487 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P06AtanPositive.lo) = N3.frac (1026279340878) 1099511627776 := root129_rdn_cert (1026279340878 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1026279340880 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1316531382933764926643498604376056010238870139802886218721543861391942920187276953385304830515247270675962128851812653503603985186422534366687567545416728911087553719878811647 rfl
  have hInt17 : (1966129607874562705745650806173507540358292858589174004287548272491032923066092677188266802908978666586867314995141968425208365903089170101821162294053607550406499788469852823 : Int) * 1099511627776 ≤ (1026279340880 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 789895473247402366709988965532504044212539016825825973310954133977919177799131122682079473896472054450633452384272252190827319400854716063129339958346727088912446280121188352 rfl
  have hBridge18 : (rup q11EdgeS004G021082P06AtanPositive.hi) = N3.frac (1026279340880) 1099511627776 := root129_rup_cert (1026279340880 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P06AtanValue.lo = N3.frac (513139670439) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G021082P06AtanValue.hi = N3.frac (64142458805) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1026279340878 : Int) * 549755813888 = (513139670439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P06AtanPositive.lo) = q11EdgeS004G021082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1026279340880 : Int) * 68719476736 = (64142458805 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P06AtanPositive.hi) = q11EdgeS004G021082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P06 : EV := ⟨⟨((-37978913297 : Rat) / 1099511627776), ((-37978913293 : Rat) / 1099511627776)⟩, ⟨((37960886143 : Rat) / 137438953472), ((607374178291 : Rat) / 2199023255552)⟩, ⟨((513139670439 : Rat) / 549755813888), ((64142458805 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G021082P06AtU_exact : edge q11EdgeS004G021082P06U q11EdgeS004G021082Y = q11EdgeS004G021082P06 := by
  refine q11Edge082_exact q11EdgeS004G021082P06U q11EdgeS004G021082Y q11EdgeS004G021082P06LogArgument q11EdgeS004G021082P06AtanArgument q11EdgeS004G021082P06LogValue q11EdgeS004G021082P06AtanValue q11EdgeS004G021082P06
    q11EdgeS004G021082P06LogArgument_exact q11EdgeS004G021082P06AtanArgument_exact q11EdgeS004G021082P06LogValue_exact q11EdgeS004G021082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P06U = N3.frac (1532134587397302947289) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (1532134587397302947289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1532134587397302947289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P06LogValue.lo = N3.frac (37960886143) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G021082P06LogValue.hi = N3.frac (607374178291) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (37960886143 : Int) * (137438953472 : Int) = (37960886143 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.lo) = N3.frac (37960886143) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (607374178291 : Int) * (2199023255552 : Int) = (607374178291 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.hi) = N3.frac (607374178291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P06AtanValue.lo = N3.frac (513139670439) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G021082P06AtanValue.hi = N3.frac (64142458805) (68719476736) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((37960886143 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-99478067329 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.lo) - (1 : Rat)) = N3.frac (-99478067329) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1532134587397302947289 : Int) * (-99478067329 : Int) * (198787655440796524647242792960000 : Int) = (-152413787642198537463425280021081 : Int) * 1446370555210134805000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.lo) - (1 : Rat))) = N3.frac (-152413787642198537463425280021081) (198787655440796524647242792960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (513139670439 : Int) * (2484845693009956558090534912 : Int) = (1819341748791290745354609375 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.lo) = N3.frac (1819341748791290745354609375) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-152413787642198537463425280021081 : Int) * 2484845693009956558090534912 + (1819341748791290745354609375 : Int) * 198787655440796524647242792960000) * (198787655440796524647242792960000 : Int) = (-6866447738895277835056530021081 : Int) * 198787655440796524647242792960000 * 2484845693009956558090534912 := rfl
  have hBridge57 : ((q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.lo)) = N3.frac (-6866447738895277835056530021081) (198787655440796524647242792960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((607374178291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1591649077261 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1591649077261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1532134587397302947289 : Int) * (-1591649077261 : Int) * (3180602487052744394355884687360000 : Int) = (-2438620602270580195652612571495429 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2438620602270580195652612571495429) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (310605711626244569761316864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (64142458805 : Int) * (310605711626244569761316864 : Int) = (227417718599354531898828125 : Int) * 289274111042026961 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.hi) = N3.frac (227417718599354531898828125) (310605711626244569761316864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (310605711626244569761316864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2438620602270580195652612571495429 : Int) * 310605711626244569761316864 + (227417718599354531898828125 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (-109863163813189789008612571495429 : Int) * 3180602487052744394355884687360000 * 310605711626244569761316864 := rfl
  have hBridge77 : ((q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.hi)) = N3.frac (-109863163813189789008612571495429) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (198787655440796524647242792960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-37978913297 : Int) * 198787655440796524647242792960000 ≤ (-6866447738895277835056530021081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68339965773778983478980083974144 rfl
  have hInt80 : (-6866447738895277835056530021081 : Int) * 1099511627776 < ((-37978913297 : Int)+1) * 198787655440796524647242792960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130447689667017541168262708985855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.lo))) = N3.frac (-37978913297) 1099511627776 := root129_rdn_cert (-37978913297 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-37978913293 : Int)-1) * 3180602487052744394355884687360000 < (-109863163813189789008612571495429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1595292866305085751631419430404095 rfl
  have hInt84 : (-109863163813189789008612571495429 : Int) * 1099511627776 ≤ (-37978913293 : Int) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1585309620747658642724465256955904 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.hi))) = N3.frac (-37978913293) 1099511627776 := root129_rup_cert (-37978913293 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P06.g.lo = N3.frac (-37978913297) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-37978913297 : Int) * 1099511627776 = (-37978913297 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.lo))) = q11EdgeS004G021082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P06.g.hi = N3.frac (-37978913293) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-37978913293 : Int) * 1099511627776 = (-37978913293 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P06AtanValue.hi))) = q11EdgeS004G021082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P06.l.lo = N3.frac (37960886143) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (37960886143 : Int) * 137438953472 = (37960886143 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.lo) = q11EdgeS004G021082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P06.l.hi = N3.frac (607374178291) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (607374178291 : Int) * 2199023255552 = (607374178291 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P06LogValue.hi) = q11EdgeS004G021082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P06.a.lo = N3.frac (513139670439) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (513139670439 : Int) * 549755813888 = (513139670439 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G021082P06AtanValue.lo = q11EdgeS004G021082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P06.a.hi = N3.frac (64142458805) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (64142458805 : Int) * 68719476736 = (64142458805 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G021082P06AtanValue.hi = q11EdgeS004G021082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P06_exact : edge (q11EdgeS004G021082X - pinnedEdge 6) q11EdgeS004G021082Y = q11EdgeS004G021082P06 := by
  rw [q11EdgeS004G021082P06U_exact]
  exact q11EdgeS004G021082P06AtU_exact

end Li2Lean.P0.Q11Data
end
