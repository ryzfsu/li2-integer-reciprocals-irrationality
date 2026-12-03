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
def q11EdgeS004G021082P08U : Rat := ((1170541948594769246039 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082P08LogArgument : Rat := ((2657401989141874321717340143977800517189521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082P08AtanArgument : Rat := ((1170541948594769246039 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082P08U_exact : q11EdgeS004G021082X - pinnedEdge 8 = q11EdgeS004G021082P08U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (40 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (1170541948594769246039 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 8) = N3.frac (1170541948594769246039) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P08U = N3.frac (1170541948594769246039) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1170541948594769246039 : Int) * 1446370555210134805000 = (1170541948594769246039 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 8) = q11EdgeS004G021082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P08LogArgument_exact : q11EdgeS004G021082P08U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P08LogArgument := by
  have hBridge1 : q11EdgeS004G021082P08U = N3.frac (1170541948594769246039) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1170541948594769246039 : Int) * (1170541948594769246039 : Int) * (2091987782978873614109490186272388025000000 : Int) = (1370168453420039408091715143977800517189521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082P08U * q11EdgeS004G021082P08U) = N3.frac (1370168453420039408091715143977800517189521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08U ^ 2) = (q11EdgeS004G021082P08U * q11EdgeS004G021082P08U) := pow_two q11EdgeS004G021082P08U
  have hBridge8 : (q11EdgeS004G021082P08U ^ 2) = N3.frac (1370168453420039408091715143977800517189521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1370168453420039408091715143977800517189521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (2657401989141874321717340143977800517189521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P08U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P08LogArgument = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2657401989141874321717340143977800517189521 : Int) * 2091987782978873614109490186272388025000000 = (2657401989141874321717340143977800517189521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082P08U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P08AtanArgument_exact : q11EdgeS004G021082P08U / q11EdgeS004G021082Y = q11EdgeS004G021082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P08U = N3.frac (1170541948594769246039) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1170541948594769246039 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (1170541948594769246039 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P08U / q11EdgeS004G021082Y) = N3.frac (1170541948594769246039) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P08AtanArgument = N3.frac (1170541948594769246039) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1170541948594769246039 : Int) * 1134563147525000000000 = (1170541948594769246039 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P08U / q11EdgeS004G021082Y) = q11EdgeS004G021082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P08LogK : Int := 0
def q11EdgeS004G021082P08LogDown : Rat := ((87292705845 : Rat) / 68719476736)
def q11EdgeS004G021082P08LogUp : Rat := ((1396683293521 : Rat) / 1099511627776)
def q11EdgeS004G021082P08LogY : Rat := ((18573229109 : Rat) / 156012182581)
theorem q11EdgeS004G021082P08LogK_exact : logRed q11EdgeS004G021082P08LogArgument = q11EdgeS004G021082P08LogK := by
  have hBridge1 : q11EdgeS004G021082P08LogArgument = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-923894798904699802081846025418452791807119 : Int) * 2657401989141874321717340143977800517189521 + (1173601440860792627465487479799003508713784 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P08LogArgument.num = (2657401989141874321717340143977800517189521 : Int) ∧ q11EdgeS004G021082P08LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (-923894798904699802081846025418452791807119) (1173601440860792627465487479799003508713784) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2657401989141874321717340143977800517189521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2657401989141874321717340143977800517189521 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2657401989141874321717340143977800517189521 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2657401989141874321717340143977800517189521 : Int) * 1 * (2091987782978873614109490186272388025000000 : Int) = (2657401989141874321717340143977800517189521 : Int) * 2091987782978873614109490186272388025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P08LogArgument / pow2z (0 : Int)) = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2657401989141874321717340143977800517189521 : Int) * 3 ≤ (4 : Int) * 2091987782978873614109490186272388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395745164489871491285940313156150548431437 rfl
  have hBridge42 : (q11EdgeS004G021082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt45 : (2 : Int) * 2091987782978873614109490186272388025000000 ≤ (2657401989141874321717340143977800517189521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3788230401467875736933040059388625501568563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2657401989141874321717340143977800517189521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G021082P08LogDown_exact : rdn (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK) = q11EdgeS004G021082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogArgument = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2657401989141874321717340143977800517189521 : Int) * 1 * (2091987782978873614109490186272388025000000 : Int) = (2657401989141874321717340143977800517189521 : Int) * 2091987782978873614109490186272388025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK) = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2091987782978873614109490186272388025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1396683293520 : Int) * 2091987782978873614109490186272388025000000 ≤ (2657401989141874321717340143977800517189521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026316940780274219064451670856805399735296 rfl
  have hInt18 : (2657401989141874321717340143977800517189521 : Int) * 1099511627776 < ((1396683293520 : Int)+1) * 2091987782978873614109490186272388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65670842198599395045038515415582625264703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK)) = N3.frac (1396683293520) 1099511627776 := root129_rdn_cert (1396683293520 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P08LogDown = N3.frac (87292705845) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1396683293520 : Int) * 68719476736 = (87292705845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK)) = q11EdgeS004G021082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P08LogUp_exact : rup (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK) = q11EdgeS004G021082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogArgument = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2657401989141874321717340143977800517189521 : Int) * 1 * (2091987782978873614109490186272388025000000 : Int) = (2657401989141874321717340143977800517189521 : Int) * 2091987782978873614109490186272388025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK) = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2091987782978873614109490186272388025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1396683293521 : Int)-1) * 2091987782978873614109490186272388025000000 < (2657401989141874321717340143977800517189521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026316940780274219064451670856805399735295 rfl
  have hInt18 : (2657401989141874321717340143977800517189521 : Int) * 1099511627776 ≤ (1396683293521 : Int) * 2091987782978873614109490186272388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65670842198599395045038515415582625264704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK)) = N3.frac (1396683293521) 1099511627776 := root129_rup_cert (1396683293521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P08LogUp = N3.frac (1396683293521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1396683293521 : Int) * 1099511627776 = (1396683293521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P08LogArgument / pow2z q11EdgeS004G021082P08LogK)) = q11EdgeS004G021082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P08LogY_exact : logCoordinate q11EdgeS004G021082P08LogDown = q11EdgeS004G021082P08LogY := by
  have hBridge1 : q11EdgeS004G021082P08LogDown = N3.frac (87292705845) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((87292705845 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (18573229109 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P08LogDown - (1 : Rat)) = N3.frac (18573229109) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((87292705845 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (156012182581 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P08LogDown + (1 : Rat)) = N3.frac (156012182581) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18573229109 : Int) * 68719476736 * (156012182581 : Int) = (18573229109 : Int) * 68719476736 * (156012182581 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P08LogDown - (1 : Rat)) / (q11EdgeS004G021082P08LogDown + (1 : Rat))) = N3.frac (18573229109) (156012182581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P08LogDown = ((q11EdgeS004G021082P08LogDown - (1 : Rat)) / (q11EdgeS004G021082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P08LogDown = N3.frac (18573229109) (156012182581) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt23 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18573229109 : Int) * 156012182581 = (18573229109 : Int) * 156012182581 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P08LogDown = q11EdgeS004G021082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P08LogH0 : Rat := ((29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028 : Rat) / 29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465)
def q11EdgeS004G021082P08LogH1 : Rat := ((408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323 : Rat) / 1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065)
def q11EdgeS004G021082P08LogH2 : Rat := ((10095022905619519397993927005971339060262497879180305052337244613279328 : Rat) / 49963668071251922139720175246829045431172000812477058658358816831831665)
def q11EdgeS004G021082P08LogH3 : Rat := ((59304183873867914301038298633766585689502726079 : Rat) / 410551161349919815141005537719902267560330367653)
def q11EdgeS004G021082P08LogH4 : Rat := ((270842495806378722442100 : Rat) / 2409640310255040702334539)
def q11EdgeS004G021082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P08LogP1 : Rat := ((344964839535404933881 : Rat) / 24339801113687279821561)
def q11EdgeS004G021082P08LogP2 : Rat := ((119000740515687674918788063542117981722161 : Rat) / 592425918253852547101018091947910920000476721)
def q11EdgeS004G021082P08LogP3 : Rat := ((41051071356588559360235859848068844489209916759733776717436841 : Rat) / 14419529024892329621852864429099291610727850162331041459843814381481)
def q11EdgeS004G021082P08LogP4 : Rat := ((14161176243282030114364216992503757602656818561506470668867324834795288075398509921 : Rat) / 350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841)
def q11EdgeS004G021082P08LogP5 : Rat := ((4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401 : Rat) / 8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801)
def q11EdgeS004G021082P08LogP6 : Rat := ((1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281 : Rat) / 207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361)
theorem q11EdgeS004G021082P08LogH6_exact : hsum (q11EdgeS004G021082P08LogY ^ 2) 6 0 = q11EdgeS004G021082P08LogH6 := by
  have hBridge1 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt2 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge6 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge8 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P08LogH5_exact : hsum (q11EdgeS004G021082P08LogY ^ 2) 5 1 = q11EdgeS004G021082P08LogH5 := by
  have hBridge1 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt2 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge6 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge8 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344964839535404933881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24339801113687279821561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH6)) = q11EdgeS004G021082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 5 0 q11EdgeS004G021082P08LogH6 q11EdgeS004G021082P08LogH5 q11EdgeS004G021082P08LogH6_exact hBridge32
theorem q11EdgeS004G021082P08LogH4_exact : hsum (q11EdgeS004G021082P08LogY ^ 2) 4 2 = q11EdgeS004G021082P08LogH4 := by
  have hBridge1 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt2 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge6 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge8 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogH4 = N3.frac (270842495806378722442100) (2409640310255040702334539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267737812250560078037171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344964839535404933881 : Int) * (1 : Int) * (267737812250560078037171 : Int) = (344964839535404933881 : Int) * 24339801113687279821561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH5) = N3.frac (344964839535404933881) (267737812250560078037171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267737812250560078037171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2409640310255040702334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 267737812250560078037171 + (344964839535404933881 : Int) * 9) * (2409640310255040702334539 : Int) = (270842495806378722442100 : Int) * 9 * 267737812250560078037171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH5)) = N3.frac (270842495806378722442100) (2409640310255040702334539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2409640310255040702334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2409640310255040702334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270842495806378722442100 : Int) * 2409640310255040702334539 = (270842495806378722442100 : Int) * 2409640310255040702334539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH5)) = q11EdgeS004G021082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 4 1 q11EdgeS004G021082P08LogH5 q11EdgeS004G021082P08LogH4 q11EdgeS004G021082P08LogH5_exact hBridge32
theorem q11EdgeS004G021082P08LogH3_exact : hsum (q11EdgeS004G021082P08LogY ^ 2) 3 3 = q11EdgeS004G021082P08LogH3 := by
  have hBridge1 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt2 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge6 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge8 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogH3 = N3.frac (59304183873867914301038298633766585689502726079) (410551161349919815141005537719902267560330367653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P08LogH4 = N3.frac (270842495806378722442100) (2409640310255040702334539) := rfl
  have hInt19 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2409640310255040702334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58650165907131402163000791102843181080047195379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344964839535404933881 : Int) * (270842495806378722442100 : Int) * (58650165907131402163000791102843181080047195379 : Int) = (93431138105216019719643932989057801350790100 : Int) * 24339801113687279821561 * 2409640310255040702334539 := rfl
  have hBridge23 : ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH4) = N3.frac (93431138105216019719643932989057801350790100) (58650165907131402163000791102843181080047195379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58650165907131402163000791102843181080047195379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (410551161349919815141005537719902267560330367653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58650165907131402163000791102843181080047195379 + (93431138105216019719643932989057801350790100 : Int) * 7) * (410551161349919815141005537719902267560330367653 : Int) = (59304183873867914301038298633766585689502726079 : Int) * 7 * 58650165907131402163000791102843181080047195379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH4)) = N3.frac (59304183873867914301038298633766585689502726079) (410551161349919815141005537719902267560330367653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410551161349919815141005537719902267560330367653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (410551161349919815141005537719902267560330367653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59304183873867914301038298633766585689502726079 : Int) * 410551161349919815141005537719902267560330367653 = (59304183873867914301038298633766585689502726079 : Int) * 410551161349919815141005537719902267560330367653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH4)) = q11EdgeS004G021082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 3 2 q11EdgeS004G021082P08LogH4 q11EdgeS004G021082P08LogH3 q11EdgeS004G021082P08LogH4_exact hBridge32
theorem q11EdgeS004G021082P08LogH2_exact : hsum (q11EdgeS004G021082P08LogY ^ 2) 2 4 = q11EdgeS004G021082P08LogH2 := by
  have hBridge1 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt2 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge6 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge8 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogH2 = N3.frac (10095022905619519397993927005971339060262497879180305052337244613279328) (49963668071251922139720175246829045431172000812477058658358816831831665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P08LogH3 = N3.frac (59304183873867914301038298633766585689502726079) (410551161349919815141005537719902267560330367653) := rfl
  have hInt19 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (410551161349919815141005537719902267560330367653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9992733614250384427944035049365809086234400162495411731671763366366333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344964839535404933881 : Int) * (59304183873867914301038298633766585689502726079 : Int) * (9992733614250384427944035049365809086234400162495411731671763366366333 : Int) = (20457858273826994009978391321105994805619543336978664133096249382599 : Int) * 24339801113687279821561 * 410551161349919815141005537719902267560330367653 := rfl
  have hBridge23 : ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH3) = N3.frac (20457858273826994009978391321105994805619543336978664133096249382599) (9992733614250384427944035049365809086234400162495411731671763366366333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9992733614250384427944035049365809086234400162495411731671763366366333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49963668071251922139720175246829045431172000812477058658358816831831665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9992733614250384427944035049365809086234400162495411731671763366366333 + (20457858273826994009978391321105994805619543336978664133096249382599 : Int) * 5) * (49963668071251922139720175246829045431172000812477058658358816831831665 : Int) = (10095022905619519397993927005971339060262497879180305052337244613279328 : Int) * 5 * 9992733614250384427944035049365809086234400162495411731671763366366333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH3)) = N3.frac (10095022905619519397993927005971339060262497879180305052337244613279328) (49963668071251922139720175246829045431172000812477058658358816831831665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49963668071251922139720175246829045431172000812477058658358816831831665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49963668071251922139720175246829045431172000812477058658358816831831665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10095022905619519397993927005971339060262497879180305052337244613279328 : Int) * 49963668071251922139720175246829045431172000812477058658358816831831665 = (10095022905619519397993927005971339060262497879180305052337244613279328 : Int) * 49963668071251922139720175246829045431172000812477058658358816831831665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH3)) = q11EdgeS004G021082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 2 3 q11EdgeS004G021082P08LogH3 q11EdgeS004G021082P08LogH2 q11EdgeS004G021082P08LogH3_exact hBridge32
theorem q11EdgeS004G021082P08LogH1_exact : hsum (q11EdgeS004G021082P08LogY ^ 2) 1 5 = q11EdgeS004G021082P08LogH1 := by
  have hBridge1 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt2 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge6 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge8 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogH1 = N3.frac (408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323) (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P08LogH2 = N3.frac (10095022905619519397993927005971339060262497879180305052337244613279328) (49963668071251922139720175246829045431172000812477058658358816831831665) := rfl
  have hInt19 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49963668071251922139720175246829045431172000812477058658358816831831665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344964839535404933881 : Int) * (10095022905619519397993927005971339060262497879180305052337244613279328 : Int) * (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) = (3482427956743274775696751239218590430209488960370150735856838114747553342234734022424111968 : Int) * 24339801113687279821561 * 49963668071251922139720175246829045431172000812477058658358816831831665 := rfl
  have hBridge23 : ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH2) = N3.frac (3482427956743274775696751239218590430209488960370150735856838114747553342234734022424111968) (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 + (3482427956743274775696751239218590430209488960370150735856838114747553342234734022424111968 : Int) * 3) * (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) = (408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323 : Int) * 3 * 1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH2)) = N3.frac (408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323) (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323 : Int) * 1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 = (408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323 : Int) * 1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH2)) = q11EdgeS004G021082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 1 4 q11EdgeS004G021082P08LogH2 q11EdgeS004G021082P08LogH1 q11EdgeS004G021082P08LogH2_exact hBridge32
theorem q11EdgeS004G021082P08LogH0_exact : hsum (q11EdgeS004G021082P08LogY ^ 2) 0 6 = q11EdgeS004G021082P08LogH0 := by
  have hBridge1 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt2 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge6 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge8 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P08LogH0 = N3.frac (29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028) (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P08LogH1 = N3.frac (408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323) (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065) := rfl
  have hInt19 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344964839535404933881 : Int) * (408851009211596314334461256927015189450369537542028107950919103639381710438546565711087288323 : Int) * (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) = (141039222786566687061495666262270951364065946759047972971469534885088998878200786579598858459574586350195398371563 : Int) * 24339801113687279821561 * 1216105743764559118676293517063389797060480145744973871645186796573902471288935495065989529065 := rfl
  have hBridge23 : ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH1) = N3.frac (141039222786566687061495666262270951364065946759047972971469534885088998878200786579598858459574586350195398371563) (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 + (141039222786566687061495666262270951364065946759047972971469534885088998878200786579598858459574586350195398371563 : Int) * 1) * (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) = (29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028 : Int) * 1 * 29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH1)) = N3.frac (29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028) (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028 : Int) * 29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 = (29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028 : Int) * 29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P08LogY ^ 2) * q11EdgeS004G021082P08LogH1)) = q11EdgeS004G021082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 0 5 q11EdgeS004G021082P08LogH1 q11EdgeS004G021082P08LogH0 q11EdgeS004G021082P08LogH1_exact hBridge32
theorem q11EdgeS004G021082P08LogP0_exact : (q11EdgeS004G021082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P08LogP0 := by
  have hBridge1 : q11EdgeS004G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P08LogP1_exact : (q11EdgeS004G021082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P08LogP1 := by
  have hBridge1 : q11EdgeS004G021082P08LogP1 = N3.frac (344964839535404933881) (24339801113687279821561) := rfl
  have hBridge2 : q11EdgeS004G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt4 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge8 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge10 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (344964839535404933881 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 1 * 24339801113687279821561 := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogP0 * (q11EdgeS004G021082P08LogY ^ 2)) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344964839535404933881 : Int) * 24339801113687279821561 = (344964839535404933881 : Int) * 24339801113687279821561 := rfl
  have hBridge19 : (q11EdgeS004G021082P08LogP0 * (q11EdgeS004G021082P08LogY ^ 2)) = q11EdgeS004G021082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 0 q11EdgeS004G021082P08LogP0 q11EdgeS004G021082P08LogP1 q11EdgeS004G021082P08LogP0_exact hBridge19
theorem q11EdgeS004G021082P08LogP2_exact : (q11EdgeS004G021082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P08LogP2 := by
  have hBridge1 : q11EdgeS004G021082P08LogP2 = N3.frac (119000740515687674918788063542117981722161) (592425918253852547101018091947910920000476721) := rfl
  have hBridge2 : q11EdgeS004G021082P08LogP1 = N3.frac (344964839535404933881) (24339801113687279821561) := rfl
  have hBridge3 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt4 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge8 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge10 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge9.trans hBridge8
  have hInt11 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592425918253852547101018091947910920000476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344964839535404933881 : Int) * (344964839535404933881 : Int) * (592425918253852547101018091947910920000476721 : Int) = (119000740515687674918788063542117981722161 : Int) * 24339801113687279821561 * 24339801113687279821561 := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogP1 * (q11EdgeS004G021082P08LogY ^ 2)) = N3.frac (119000740515687674918788063542117981722161) (592425918253852547101018091947910920000476721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592425918253852547101018091947910920000476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592425918253852547101018091947910920000476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119000740515687674918788063542117981722161 : Int) * 592425918253852547101018091947910920000476721 = (119000740515687674918788063542117981722161 : Int) * 592425918253852547101018091947910920000476721 := rfl
  have hBridge19 : (q11EdgeS004G021082P08LogP1 * (q11EdgeS004G021082P08LogY ^ 2)) = q11EdgeS004G021082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 1 q11EdgeS004G021082P08LogP1 q11EdgeS004G021082P08LogP2 q11EdgeS004G021082P08LogP1_exact hBridge19
theorem q11EdgeS004G021082P08LogP3_exact : (q11EdgeS004G021082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P08LogP3 := by
  have hBridge1 : q11EdgeS004G021082P08LogP3 = N3.frac (41051071356588559360235859848068844489209916759733776717436841) (14419529024892329621852864429099291610727850162331041459843814381481) := rfl
  have hBridge2 : q11EdgeS004G021082P08LogP2 = N3.frac (119000740515687674918788063542117981722161) (592425918253852547101018091947910920000476721) := rfl
  have hBridge3 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt4 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge8 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge10 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge9.trans hBridge8
  have hInt11 : (592425918253852547101018091947910920000476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14419529024892329621852864429099291610727850162331041459843814381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119000740515687674918788063542117981722161 : Int) * (344964839535404933881 : Int) * (14419529024892329621852864429099291610727850162331041459843814381481 : Int) = (41051071356588559360235859848068844489209916759733776717436841 : Int) * 592425918253852547101018091947910920000476721 * 24339801113687279821561 := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogP2 * (q11EdgeS004G021082P08LogY ^ 2)) = N3.frac (41051071356588559360235859848068844489209916759733776717436841) (14419529024892329621852864429099291610727850162331041459843814381481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14419529024892329621852864429099291610727850162331041459843814381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14419529024892329621852864429099291610727850162331041459843814381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41051071356588559360235859848068844489209916759733776717436841 : Int) * 14419529024892329621852864429099291610727850162331041459843814381481 = (41051071356588559360235859848068844489209916759733776717436841 : Int) * 14419529024892329621852864429099291610727850162331041459843814381481 := rfl
  have hBridge19 : (q11EdgeS004G021082P08LogP2 * (q11EdgeS004G021082P08LogY ^ 2)) = q11EdgeS004G021082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 2 q11EdgeS004G021082P08LogP2 q11EdgeS004G021082P08LogP3 q11EdgeS004G021082P08LogP2_exact hBridge19
theorem q11EdgeS004G021082P08LogP4_exact : (q11EdgeS004G021082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P08LogP4 := by
  have hBridge1 : q11EdgeS004G021082P08LogP4 = N3.frac (14161176243282030114364216992503757602656818561506470668867324834795288075398509921) (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841) := rfl
  have hBridge2 : q11EdgeS004G021082P08LogP3 = N3.frac (41051071356588559360235859848068844489209916759733776717436841) (14419529024892329621852864429099291610727850162331041459843814381481) := rfl
  have hBridge3 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt4 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge8 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge10 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge9.trans hBridge8
  have hInt11 : (14419529024892329621852864429099291610727850162331041459843814381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41051071356588559360235859848068844489209916759733776717436841 : Int) * (344964839535404933881 : Int) * (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 : Int) = (14161176243282030114364216992503757602656818561506470668867324834795288075398509921 : Int) * 14419529024892329621852864429099291610727850162331041459843814381481 * 24339801113687279821561 := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogP3 * (q11EdgeS004G021082P08LogY ^ 2)) = N3.frac (14161176243282030114364216992503757602656818561506470668867324834795288075398509921) (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14161176243282030114364216992503757602656818561506470668867324834795288075398509921 : Int) * 350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 = (14161176243282030114364216992503757602656818561506470668867324834795288075398509921 : Int) * 350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 := rfl
  have hBridge19 : (q11EdgeS004G021082P08LogP3 * (q11EdgeS004G021082P08LogY ^ 2)) = q11EdgeS004G021082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 3 q11EdgeS004G021082P08LogP3 q11EdgeS004G021082P08LogP4 q11EdgeS004G021082P08LogP3_exact hBridge19
theorem q11EdgeS004G021082P08LogP5_exact : (q11EdgeS004G021082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P08LogP5 := by
  have hBridge1 : q11EdgeS004G021082P08LogP5 = N3.frac (4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401) (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801) := rfl
  have hBridge2 : q11EdgeS004G021082P08LogP4 = N3.frac (14161176243282030114364216992503757602656818561506470668867324834795288075398509921) (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841) := rfl
  have hBridge3 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt4 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge8 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge10 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge9.trans hBridge8
  have hInt11 : (350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14161176243282030114364216992503757602656818561506470668867324834795288075398509921 : Int) * (344964839535404933881 : Int) * (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 : Int) = (4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401 : Int) * 350968468618920380570358879383373678805333375395374854731655641146869400083386867262911841 * 24339801113687279821561 := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogP4 * (q11EdgeS004G021082P08LogY ^ 2)) = N3.frac (4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401) (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401 : Int) * 8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 = (4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401 : Int) * 8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 := rfl
  have hBridge19 : (q11EdgeS004G021082P08LogP4 * (q11EdgeS004G021082P08LogY ^ 2)) = q11EdgeS004G021082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 4 q11EdgeS004G021082P08LogP4 q11EdgeS004G021082P08LogP5 q11EdgeS004G021082P08LogP4_exact hBridge19
theorem q11EdgeS004G021082P08LogP6_exact : (q11EdgeS004G021082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P08LogP6 := by
  have hBridge1 : q11EdgeS004G021082P08LogP6 = N3.frac (1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281) (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361) := rfl
  have hBridge2 : q11EdgeS004G021082P08LogP5 = N3.frac (4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401) (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801) := rfl
  have hBridge3 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hInt4 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge8 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge10 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge9.trans hBridge8
  have hInt11 : (8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4885107890396373980206407005996747415519346399216816263601224484214434047223387295916754665978927533401 : Int) * (344964839535404933881 : Int) * (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 : Int) = (1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281 : Int) * 8542502723359917398350753654491733883109294784463905354146616348703979006200781415298486135845663875555754003801 * 24339801113687279821561 := rfl
  have hBridge15 : (q11EdgeS004G021082P08LogP5 * (q11EdgeS004G021082P08LogY ^ 2)) = N3.frac (1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281) (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281 : Int) * 207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 = (1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281 : Int) * 207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 := rfl
  have hBridge19 : (q11EdgeS004G021082P08LogP5 * (q11EdgeS004G021082P08LogY ^ 2)) = q11EdgeS004G021082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08LogY ^ 2) 5 q11EdgeS004G021082P08LogP5 q11EdgeS004G021082P08LogP6 q11EdgeS004G021082P08LogP5_exact hBridge19
def q11EdgeS004G021082P08LogPositive : QI := ⟨((263040832371 : Rat) / 1099511627776), ((263040832377 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P08LogPositive_exact : logPos q11EdgeS004G021082P08LogArgument q11EdgeS004G021082P08LogK = q11EdgeS004G021082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P08LogArgument q11EdgeS004G021082P08LogK q11EdgeS004G021082P08LogDown q11EdgeS004G021082P08LogUp q11EdgeS004G021082P08LogY q11EdgeS004G021082P08LogH0 q11EdgeS004G021082P08LogP6 q11EdgeS004G021082P08LogPositive
    q11EdgeS004G021082P08LogDown_exact q11EdgeS004G021082P08LogUp_exact q11EdgeS004G021082P08LogY_exact q11EdgeS004G021082P08LogH0_exact q11EdgeS004G021082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P08LogDown = N3.frac (87292705845) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G021082P08LogUp = N3.frac (1396683293521) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P08LogY = N3.frac (18573229109) (156012182581) := rfl
  have hBridge7 : q11EdgeS004G021082P08LogH0 = N3.frac (29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028) (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465) := rfl
  have hBridge8 : q11EdgeS004G021082P08LogP6 = N3.frac (1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281) (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (87292705845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87292705844 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (156012182581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156012182580 rfl
  have hInt15 : (0 : Int) * 156012182581 ≤ (18573229109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18573229109 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G021082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18573229109 : Int) * (29740811159228680472346857079076128856337772374926480025089495183144376255363908390588853319164799915150883021542028 : Int) * (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 : Int) = (552382899547858162136652515445759471301567593010200560536899262265692415215773360708094232118442929352241110662758268516493052 : Int) * 156012182581 * 29599771936442113785285361412813857904973706428167432052118025648259287256485707604009254460705225328800687623170465 := rfl
  have hBridge21 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0) = N3.frac (552382899547858162136652515445759471301567593010200560536899262265692415215773360708094232118442929352241110662758268516493052) (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (552382899547858162136652515445759471301567593010200560536899262265692415215773360708094232118442929352241110662758268516493052 : Int) * (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 : Int) = (1104765799095716324273305030891518942603135186020401121073798524531384830431546721416188464236885858704482221325516537032986104 : Int) * 1 * 4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) = N3.frac (1104765799095716324273305030891518942603135186020401121073798524531384830431546721416188464236885858704482221325516537032986104) (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32438492535318626727778818873062300324288610170864312974544742494085175132859344180310988142346379500823139566914452654736468618666472251576404741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18573229109 : Int) * (1685190459523725663324914385346700152496561152498252040614792906196629344498001584850041537559084927170889023598852824059281 : Int) * (32438492535318626727778818873062300324288610170864312974544742494085175132859344180310988142346379500823139566914452654736468618666472251576404741 : Int) = (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629 : Int) * 156012182581 * 207922817299712338339360898739904927144752372604872512398511372596212183318223609438544171240116467381473275069497328351952162595753361 := rfl
  have hBridge31 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) = N3.frac (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629) (32438492535318626727778818873062300324288610170864312974544742494085175132859344180310988142346379500823139566914452654736468618666472251576404741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (156012182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18573229109 : Int) * (18573229109 : Int) * (24339801113687279821561 : Int) = (344964839535404933881 : Int) * 156012182581 * 156012182581 := rfl
  have hBridge36 : (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) = N3.frac (344964839535404933881) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G021082P08LogY ^ 2) = (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogY) := pow_two q11EdgeS004G021082P08LogY
  have hBridge38 : (q11EdgeS004G021082P08LogY ^ 2) = N3.frac (344964839535404933881) (24339801113687279821561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 24339801113687279821561 - (344964839535404933881 : Int) * 1) * (24339801113687279821561 : Int) = (23994836274151874887680 : Int) * 1 * 24339801113687279821561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2)) = N3.frac (23994836274151874887680) (24339801113687279821561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32438492535318626727778818873062300324288610170864312974544742494085175132859344180310988142346379500823139566914452654736468618666472251576404741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (24339801113687279821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31978745994254084450998433707651254100387877152731509476606685385028976549377833387046468181120748930672407250045162437208734537695055073855406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23994836274151874887680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629 : Int) * 24339801113687279821561 * (31978745994254084450998433707651254100387877152731509476606685385028976549377833387046468181120748930672407250045162437208734537695055073855406080 : Int) = (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629 : Int) * 32438492535318626727778818873062300324288610170864312974544742494085175132859344180310988142346379500823139566914452654736468618666472251576404741 * (23994836274151874887680 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))) = N3.frac (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629) (31978745994254084450998433707651254100387877152731509476606685385028976549377833387046468181120748930672407250045162437208734537695055073855406080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31978745994254084450998433707651254100387877152731509476606685385028976549377833387046468181120748930672407250045162437208734537695055073855406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629 : Int) * (15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 : Int) = (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629 : Int) * 1 * 31978745994254084450998433707651254100387877152731509476606685385028976549377833387046468181120748930672407250045162437208734537695055073855406080 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2)))) = N3.frac (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629) (15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G021082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G021082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G021082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G021082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1396683293521 : Int) * 68719476736 - (87292705845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS004G021082P08LogUp - q11EdgeS004G021082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1396683293520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (87292705845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1396683293520 : Int) = (1 : Int) * 1099511627776 * (87292705845 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G021082P08LogUp - q11EdgeS004G021082P08LogDown) / q11EdgeS004G021082P08LogDown) = N3.frac (1) (1396683293520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1104765799095716324273305030891518942603135186020401121073798524531384830431546721416188464236885858704482221325516537032986104 : Int) * 15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 - (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629 : Int) * 4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165) * (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) = (176724496469115810652353066889339448475759740594783040250853971148929927547313473322470036557205643168832296016163739934139076367906591304420554265 : Int) * 4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 * 15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) = N3.frac (176724496469115810652353066889339448475759740594783040250853971148929927547313473322470036557205643168832296016163739934139076367906591304420554265) (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G021082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((176724496469115810652353066889339448475759740594783040250853971148929927547313473322470036557205643168832296016163739934139076367906591304420554265 : Int) * 1 + (0 : Int) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448) * (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) = (176724496469115810652353066889339448475759740594783040250853971148929927547313473322470036557205643168832296016163739934139076367906591304420554265 : Int) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) + ((q11EdgeS004G021082P08LogK : Rat) * L2.lo)) = N3.frac (176724496469115810652353066889339448475759740594783040250853971148929927547313473322470036557205643168832296016163739934139076367906591304420554265) (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3693545162336346754090319093233719848594799811140489344548072161970846791453139756203867074919446501492663037380216261497608839103778861030299402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1104765799095716324273305030891518942603135186020401121073798524531384830431546721416188464236885858704482221325516537032986104 : Int) * 15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 + (31299428497035147766196633586854174329443868619979122872365321861377942618913872028064924885251512976733501030514801210824693410810629 : Int) * 4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165) * (3693545162336346754090319093233719848594799811140489344548072161970846791453139756203867074919446501492663037380216261497608839103778861030299402240 : Int) = (883622482360039389227395572714680087095925331514118268556700210511682416436523976102288391662994211141147679076069577146793219998933964877897281923 : Int) * 4617925023704166983407516835922487712437748035275550770552948925197468808287774791133671854537232304017598635224417511666670165 * 15989372997127042225499216853825627050193938576365754738303342692514488274688916693523234090560374465336203625022581218604367268847527536927703040 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) = N3.frac (883622482360039389227395572714680087095925331514118268556700210511682416436523976102288391662994211141147679076069577146793219998933964877897281923) (3693545162336346754090319093233719848594799811140489344548072161970846791453139756203867074919446501492663037380216261497608839103778861030299402240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3693545162336346754090319093233719848594799811140489344548072161970846791453139756203867074919446501492663037380216261497608839103778861030299402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1396683293520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((883622482360039389227395572714680087095925331514118268556700210511682416436523976102288391662994211141147679076069577146793219998933964877897281923 : Int) * 1396683293520 + (1 : Int) * 3693545162336346754090319093233719848594799811140489344548072161970846791453139756203867074919446501492663037380216261497608839103778861030299402240) * (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) = (176724496472536780164204165795540237671207905841913839851270621966547483699840301323753040638853038265019751334150190510605126848673674223896627687 : Int) * 3693545162336346754090319093233719848594799811140489344548072161970846791453139756203867074919446501492663037380216261497608839103778861030299402240 * 1396683293520 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) + ((q11EdgeS004G021082P08LogUp - q11EdgeS004G021082P08LogDown) / q11EdgeS004G021082P08LogDown)) = N3.frac (176724496472536780164204165795540237671207905841913839851270621966547483699840301323753040638853038265019751334150190510605126848673674223896627687) (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G021082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((176724496472536780164204165795540237671207905841913839851270621966547483699840301323753040638853038265019751334150190510605126848673674223896627687 : Int) * 1 + (0 : Int) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448) * (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Int) = (176724496472536780164204165795540237671207905841913839851270621966547483699840301323753040638853038265019751334150190510605126848673674223896627687 : Int) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) + ((q11EdgeS004G021082P08LogUp - q11EdgeS004G021082P08LogDown) / q11EdgeS004G021082P08LogDown)) + ((q11EdgeS004G021082P08LogK : Rat) * L2.hi)) = N3.frac (176724496472536780164204165795540237671207905841913839851270621966547483699840301323753040638853038265019751334150190510605126848673674223896627687) (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (263040832371 : Int) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 ≤ (176724496469115810652353066889339448475759740594783040250853971148929927547313473322470036557205643168832296016163739934139076367906591304420554265 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484895629186204380725101251192627054755823797738354730396671186198674285873939540828958557089016721508239175469025277641148999258152881071620882432 rfl
  have hInt114 : (176724496469115810652353066889339448475759740594783040250853971148929927547313473322470036557205643168832296016163739934139076367906591304420554265 : Int) * 1099511627776 < ((263040832371 : Int)+1) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253813403281064970092962567454116914963136164489743138512943246195495072416688410411814857894872578790293432007017974658372768562602891134438998015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) + ((q11EdgeS004G021082P08LogK : Rat) * L2.lo))) = N3.frac (263040832371) 1099511627776 := root129_rdn_cert (263040832371 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((263040832377 : Int)-1) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 < (176724496472536780164204165795540237671207905841913839851270621966547483699840301323753040638853038265019751334150190510605126848673674223896627687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552746223397327507925985026141952786866442768836427494141479487727683885621452218880470872048839308326126102131569737853542882066677841349432049663 rfl
  have hInt118 : (176724496472536780164204165795540237671207905841913839851270621966547483699840301323753040638853038265019751334150190510605126848673674223896627687 : Int) * 1099511627776 ≤ (263040832377 : Int) * 738709032467269350818063818646743969718959962228097868909614432394169358290627951240773414983889300298532607476043252299521767820755772206059880448 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185962809069941842892078792504791182852517193391670374768134944666485472669175732360302542935049991972406505344473514445978885754077930856627830784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) + ((q11EdgeS004G021082P08LogUp - q11EdgeS004G021082P08LogDown) / q11EdgeS004G021082P08LogDown)) + ((q11EdgeS004G021082P08LogK : Rat) * L2.hi))) = N3.frac (263040832377) 1099511627776 := root129_rup_cert (263040832377 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G021082P08LogPositive.lo = N3.frac (263040832371) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G021082P08LogPositive.hi = N3.frac (263040832377) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (263040832371 : Int) * 1099511627776 = (263040832371 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) + ((q11EdgeS004G021082P08LogK : Rat) * L2.lo))) = q11EdgeS004G021082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (263040832377 : Int) * 1099511627776 = (263040832377 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P08LogY * q11EdgeS004G021082P08LogP6) / ((1 : Rat) - (q11EdgeS004G021082P08LogY ^ 2))))) + ((q11EdgeS004G021082P08LogUp - q11EdgeS004G021082P08LogDown) / q11EdgeS004G021082P08LogDown)) + ((q11EdgeS004G021082P08LogK : Rat) * L2.hi))) = q11EdgeS004G021082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G021082P08LogValue : QI := ⟨((263040832371 : Rat) / 1099511627776), ((263040832377 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P08LogValue_exact : logI q11EdgeS004G021082P08LogArgument = q11EdgeS004G021082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P08LogArgument q11EdgeS004G021082P08LogK q11EdgeS004G021082P08LogPositive q11EdgeS004G021082P08LogValue q11EdgeS004G021082P08LogK_exact q11EdgeS004G021082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P08LogArgument = N3.frac (2657401989141874321717340143977800517189521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (2657401989141874321717340143977800517189521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657401989141874321717340143977800517189520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P08LogPositive.lo = N3.frac (263040832371) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082P08LogPositive.hi = N3.frac (263040832377) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082P08LogValue.lo = N3.frac (263040832371) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082P08LogValue.hi = N3.frac (263040832377) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (263040832371 : Int) * 1099511627776 = (263040832371 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082P08LogPositive.lo = q11EdgeS004G021082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (263040832377 : Int) * 1099511627776 = (263040832377 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082P08LogPositive.hi = q11EdgeS004G021082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P08AtanMagnitude : Rat := ((1170541948594769246039 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082P08AtanReduced : Rat := ((1134563147525000000000 : Rat) / 1170541948594769246039)
def q11EdgeS004G021082P08AtanRatio : Rat := ((1026626744315692261883 : Rat) / 8085857236954076984156)
def q11EdgeS004G021082P08AtanDown : Rat := ((139600293411 : Rat) / 1099511627776)
def q11EdgeS004G021082P08AtanUp : Rat := ((34900073353 : Rat) / 274877906944)
def q11EdgeS004G021082P08AtanIndex : Nat := 3
theorem q11EdgeS004G021082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P08AtanArgument = q11EdgeS004G021082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P08AtanArgument = N3.frac (1170541948594769246039) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (1170541948594769246039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170541948594769246039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P08AtanMagnitude = N3.frac (1170541948594769246039) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1170541948594769246039 : Int) * 1134563147525000000000 = (1170541948594769246039 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082P08AtanArgument = q11EdgeS004G021082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P08AtanMagnitude = q11EdgeS004G021082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P08AtanMagnitude = N3.frac (1170541948594769246039) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (1170541948594769246039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35978801069769246038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (1170541948594769246039 : Int) = (1134563147525000000000 : Int) * 1 * (1170541948594769246039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P08AtanMagnitude) = N3.frac (1134563147525000000000) (1170541948594769246039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P08AtanReduced = N3.frac (1134563147525000000000) (1170541948594769246039) := rfl
  have hInt14 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 1170541948594769246039 = (1134563147525000000000 : Int) * 1170541948594769246039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P08AtanMagnitude) = q11EdgeS004G021082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P08AtanIndex_exact : atIdx q11EdgeS004G021082P08AtanReduced = q11EdgeS004G021082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P08AtanReduced = N3.frac (1134563147525000000000) (1170541948594769246039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1170541948594769246039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170541948594769246038 rfl
  have hInt12 : (1 : Int) * 1170541948594769246039 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7905963231605230753961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1170541948594769246039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170541948594769246038 rfl
  have hInt24 : (3 : Int) * 1170541948594769246039 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5564879334415692261883 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1170541948594769246039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170541948594769246038 rfl
  have hInt36 : (5 : Int) * 1170541948594769246039 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3223795437226153769805 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G021082P08AtanIndex]
theorem q11EdgeS004G021082P08AtanRatio_exact : (q11EdgeS004G021082P08AtanReduced - (q11EdgeS004G021082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P08AtanReduced * ((q11EdgeS004G021082P08AtanIndex : Rat) / 4)) = q11EdgeS004G021082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P08AtanReduced = N3.frac (1134563147525000000000) (1170541948594769246039) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G021082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G021082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4682167794379076984156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 4 - (3 : Int) * 1170541948594769246039) * (4682167794379076984156 : Int) = (1026626744315692261883 : Int) * 1170541948594769246039 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082P08AtanReduced - ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1026626744315692261883) (4682167794379076984156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (3 : Int) * (1170541948594769246039 : Int) = (850922360643750000000 : Int) * 1170541948594769246039 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082P08AtanReduced * ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (850922360643750000000) (1170541948594769246039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1170541948594769246039 + (850922360643750000000 : Int) * 1) * (1170541948594769246039 : Int) = (2021464309238519246039 : Int) * 1 * 1170541948594769246039 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P08AtanReduced * ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2021464309238519246039) (1170541948594769246039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4682167794379076984156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1170541948594769246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8085857236954076984156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2021464309238519246039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1026626744315692261883 : Int) * 1170541948594769246039 * (8085857236954076984156 : Int) = (1026626744315692261883 : Int) * 4682167794379076984156 * (2021464309238519246039 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P08AtanReduced - ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P08AtanReduced * ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1026626744315692261883) (8085857236954076984156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P08AtanRatio = N3.frac (1026626744315692261883) (8085857236954076984156) := rfl
  have hInt35 : (8085857236954076984156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8085857236954076984156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1026626744315692261883 : Int) * 8085857236954076984156 = (1026626744315692261883 : Int) * 8085857236954076984156 := rfl
  have hBridge38 : ((q11EdgeS004G021082P08AtanReduced - ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P08AtanReduced * ((q11EdgeS004G021082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P08AtanDown_exact : rdn q11EdgeS004G021082P08AtanRatio = q11EdgeS004G021082P08AtanDown := by
  have hBridge1 : q11EdgeS004G021082P08AtanRatio = N3.frac (1026626744315692261883) (8085857236954076984156) := rfl
  have hInt2 : 0 < (8085857236954076984156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (139600293411 : Int) * 8085857236954076984156 ≤ (1026626744315692261883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2675255162405010666092 rfl
  have hInt4 : (1026626744315692261883 : Int) * 1099511627776 < ((139600293411 : Int)+1) * 8085857236954076984156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5410602074549066318063 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P08AtanRatio) = N3.frac (139600293411) 1099511627776 := root129_rdn_cert (139600293411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139600293411 : Int) * 1099511627776 = (139600293411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P08AtanRatio) = q11EdgeS004G021082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P08AtanUp_exact : rup q11EdgeS004G021082P08AtanRatio = q11EdgeS004G021082P08AtanUp := by
  have hBridge1 : q11EdgeS004G021082P08AtanRatio = N3.frac (1026626744315692261883) (8085857236954076984156) := rfl
  have hInt2 : 0 < (8085857236954076984156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((139600293412 : Int)-1) * 8085857236954076984156 < (1026626744315692261883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675255162405010666091 rfl
  have hInt4 : (1026626744315692261883 : Int) * 1099511627776 ≤ (139600293412 : Int) * 8085857236954076984156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5410602074549066318064 rfl
  have hBridge5 : (rup q11EdgeS004G021082P08AtanRatio) = N3.frac (139600293412) 1099511627776 := root129_rup_cert (139600293412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P08AtanUp = N3.frac (34900073353) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139600293412 : Int) * 274877906944 = (34900073353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P08AtanRatio) = q11EdgeS004G021082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P08AtanH0 : Rat := ((988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G021082P08AtanH1 : Rat := ((814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G021082P08AtanH2 : Rat := ((134500090557330867302861367899760040051568553969003114607284739178153757077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G021082P08AtanH3 : Rat := ((15877609041606257683186340831140996404290745802935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G021082P08AtanH4 : Rat := ((13122789838476985311633647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P08AtanP1 : Rat := ((19488241920437290014921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082P08AtanP2 : Rat := ((379791573149489313600152937933789608402636241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082P08AtanP3 : Rat := ((7401470056880703130583936848360177757389588675135886268802625351961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082P08AtanP4 : Rat := ((144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082P08AtanP5 : Rat := ((2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082P08AtanP6 : Rat := ((54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082P08AtanH6_exact : hsum (-q11EdgeS004G021082P08AtanDown ^ 2) 6 0 = q11EdgeS004G021082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge8 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (-19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P08AtanH5_exact : hsum (-q11EdgeS004G021082P08AtanDown ^ 2) 5 1 = q11EdgeS004G021082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge8 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (-19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19488241920437290014921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH6)) = q11EdgeS004G021082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P08AtanDown ^ 2) 5 0 q11EdgeS004G021082P08AtanH6 q11EdgeS004G021082P08AtanH5 q11EdgeS004G021082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d44e8b451d275b9a : q11EdgeS004G021082P08AtanH4 = N3.frac (13122789838476985311633647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanH4_exact : hsum (-q11EdgeS004G021082P08AtanDown ^ 2) 4 2 = q11EdgeS004G021082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge8 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (-19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P08AtanH4 = N3.frac (13122789838476985311633647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d44e8b451d275b9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19488241920437290014921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19488241920437290014921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH5) = N3.frac (-19488241920437290014921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19488241920437290014921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13122789838476985311633647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH5)) = N3.frac (13122789838476985311633647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13122789838476985311633647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13122789838476985311633647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH5)) = q11EdgeS004G021082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P08AtanDown ^ 2) 4 1 q11EdgeS004G021082P08AtanH5 q11EdgeS004G021082P08AtanH4 q11EdgeS004G021082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5469077b79e78ff : q11EdgeS004G021082P08AtanH3 = N3.frac (15877609041606257683186340831140996404290745802935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanH3_exact : hsum (-q11EdgeS004G021082P08AtanDown ^ 2) 3 3 = q11EdgeS004G021082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge8 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (-19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P08AtanH3 = N3.frac (15877609041606257683186340831140996404290745802935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5469077b79e78ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P08AtanH4 = N3.frac (13122789838476985311633647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d44e8b451d275b9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19488241920437290014921 : Int) * (13122789838476985311633647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-28415567004810631007741761248302401703501738543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH4) = N3.frac (-28415567004810631007741761248302401703501738543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-28415567004810631007741761248302401703501738543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15877609041606257683186340831140996404290745802935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH4)) = N3.frac (15877609041606257683186340831140996404290745802935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15877609041606257683186340831140996404290745802935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15877609041606257683186340831140996404290745802935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH4)) = q11EdgeS004G021082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P08AtanDown ^ 2) 3 2 q11EdgeS004G021082P08AtanH4 q11EdgeS004G021082P08AtanH3 q11EdgeS004G021082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_27fb41adf65aae9c : q11EdgeS004G021082P08AtanH2 = N3.frac (134500090557330867302861367899760040051568553969003114607284739178153757077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanH2_exact : hsum (-q11EdgeS004G021082P08AtanDown ^ 2) 2 4 = q11EdgeS004G021082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge8 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (-19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P08AtanH2 = N3.frac (134500090557330867302861367899760040051568553969003114607284739178153757077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27fb41adf65aae9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P08AtanH3 = N3.frac (15877609041606257683186340831140996404290745802935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5469077b79e78ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-19488241920437290014921 : Int) * (15877609041606257683186340831140996404290745802935 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-309426686120945215010507931488937133429541218083909033615787664275593135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH3) = N3.frac (-309426686120945215010507931488937133429541218083909033615787664275593135) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-309426686120945215010507931488937133429541218083909033615787664275593135 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134500090557330867302861367899760040051568553969003114607284739178153757077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH3)) = N3.frac (134500090557330867302861367899760040051568553969003114607284739178153757077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134500090557330867302861367899760040051568553969003114607284739178153757077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134500090557330867302861367899760040051568553969003114607284739178153757077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH3)) = q11EdgeS004G021082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P08AtanDown ^ 2) 2 3 q11EdgeS004G021082P08AtanH3 q11EdgeS004G021082P08AtanH2 q11EdgeS004G021082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd573ef1f1bbeb4e : q11EdgeS004G021082P08AtanH1 = N3.frac (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanH1_exact : hsum (-q11EdgeS004G021082P08AtanDown ^ 2) 1 5 = q11EdgeS004G021082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge8 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (-19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P08AtanH1 = N3.frac (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd573ef1f1bbeb4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P08AtanH2 = N3.frac (134500090557330867302861367899760040051568553969003114607284739178153757077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27fb41adf65aae9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19488241920437290014921 : Int) * (134500090557330867302861367899760040051568553969003114607284739178153757077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2621170303101987118088271312021448089068737793558978849274810557186077413523998517549433539345917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH2) = N3.frac (-2621170303101987118088271312021448089068737793558978849274810557186077413523998517549433539345917) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2621170303101987118088271312021448089068737793558978849274810557186077413523998517549433539345917 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH2)) = N3.frac (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH2)) = q11EdgeS004G021082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P08AtanDown ^ 2) 1 4 q11EdgeS004G021082P08AtanH2 q11EdgeS004G021082P08AtanH1 q11EdgeS004G021082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_59b986348646320c : q11EdgeS004G021082P08AtanH0 = N3.frac (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanH0_exact : hsum (-q11EdgeS004G021082P08AtanDown ^ 2) 0 6 = q11EdgeS004G021082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge8 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (-19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P08AtanH0 = N3.frac (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_59b986348646320c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P08AtanH1 = N3.frac (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd573ef1f1bbeb4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19488241920437290014921 : Int) * (814491497920244420367818542939213219854835027726634379881786587339996362184974616206192102852544009 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-5291002451203023042978931490170635149981093776710959895084670470860225479058256596201792524155570575969212872119473052763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH1) = N3.frac (-5291002451203023042978931490170635149981093776710959895084670470860225479058256596201792524155570575969212872119473052763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-5291002451203023042978931490170635149981093776710959895084670470860225479058256596201792524155570575969212872119473052763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH1)) = N3.frac (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P08AtanDown ^ 2)) * q11EdgeS004G021082P08AtanH1)) = q11EdgeS004G021082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P08AtanDown ^ 2) 0 5 q11EdgeS004G021082P08AtanH1 q11EdgeS004G021082P08AtanH0 q11EdgeS004G021082P08AtanH1_exact hBridge33
theorem q11EdgeS004G021082P08AtanP0_exact : (q11EdgeS004G021082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_48d434ab9e97a326 : q11EdgeS004G021082P08AtanP1 = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanP1_exact : (q11EdgeS004G021082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P08AtanP1 = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48d434ab9e97a326
  have hBridge2 : q11EdgeS004G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge10 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19488241920437290014921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08AtanP0 * (q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19488241920437290014921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19488241920437290014921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P08AtanP0 * (q11EdgeS004G021082P08AtanDown ^ 2)) = q11EdgeS004G021082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08AtanDown ^ 2) 0 q11EdgeS004G021082P08AtanP0 q11EdgeS004G021082P08AtanP1 q11EdgeS004G021082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a64b946a70e77d44 : q11EdgeS004G021082P08AtanP2 = N3.frac (379791573149489313600152937933789608402636241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanP2_exact : (q11EdgeS004G021082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P08AtanP2 = N3.frac (379791573149489313600152937933789608402636241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a64b946a70e77d44
  have hBridge2 : q11EdgeS004G021082P08AtanP1 = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48d434ab9e97a326
  have hBridge3 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge10 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19488241920437290014921 : Int) * (19488241920437290014921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (379791573149489313600152937933789608402636241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08AtanP1 * (q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (379791573149489313600152937933789608402636241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379791573149489313600152937933789608402636241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (379791573149489313600152937933789608402636241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P08AtanP1 * (q11EdgeS004G021082P08AtanDown ^ 2)) = q11EdgeS004G021082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08AtanDown ^ 2) 1 q11EdgeS004G021082P08AtanP1 q11EdgeS004G021082P08AtanP2 q11EdgeS004G021082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fea6fcb08ab7d40a : q11EdgeS004G021082P08AtanP3 = N3.frac (7401470056880703130583936848360177757389588675135886268802625351961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanP3_exact : (q11EdgeS004G021082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P08AtanP3 = N3.frac (7401470056880703130583936848360177757389588675135886268802625351961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fea6fcb08ab7d40a
  have hBridge2 : q11EdgeS004G021082P08AtanP2 = N3.frac (379791573149489313600152937933789608402636241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a64b946a70e77d44
  have hBridge3 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge10 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379791573149489313600152937933789608402636241 : Int) * (19488241920437290014921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7401470056880703130583936848360177757389588675135886268802625351961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08AtanP2 * (q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (7401470056880703130583936848360177757389588675135886268802625351961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7401470056880703130583936848360177757389588675135886268802625351961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7401470056880703130583936848360177757389588675135886268802625351961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P08AtanP2 * (q11EdgeS004G021082P08AtanDown ^ 2)) = q11EdgeS004G021082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08AtanDown ^ 2) 2 q11EdgeS004G021082P08AtanP2 q11EdgeS004G021082P08AtanP3 q11EdgeS004G021082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07b47848c9ce8324 : q11EdgeS004G021082P08AtanP4 = N3.frac (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanP4_exact : (q11EdgeS004G021082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P08AtanP4 = N3.frac (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07b47848c9ce8324
  have hBridge2 : q11EdgeS004G021082P08AtanP3 = N3.frac (7401470056880703130583936848360177757389588675135886268802625351961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fea6fcb08ab7d40a
  have hBridge3 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge10 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7401470056880703130583936848360177757389588675135886268802625351961 : Int) * (19488241920437290014921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08AtanP3 * (q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P08AtanP3 * (q11EdgeS004G021082P08AtanDown ^ 2)) = q11EdgeS004G021082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08AtanDown ^ 2) 3 q11EdgeS004G021082P08AtanP3 q11EdgeS004G021082P08AtanP4 q11EdgeS004G021082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_836c0ab9b650f4cc : q11EdgeS004G021082P08AtanP5 = N3.frac (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanP5_exact : (q11EdgeS004G021082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P08AtanP5 = N3.frac (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_836c0ab9b650f4cc
  have hBridge2 : q11EdgeS004G021082P08AtanP4 = N3.frac (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07b47848c9ce8324
  have hBridge3 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge10 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144241639035363892140131809557535520586073715636251546029791935918328373462082998566610081 : Int) * (19488241920437290014921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08AtanP4 * (q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P08AtanP4 * (q11EdgeS004G021082P08AtanDown ^ 2)) = q11EdgeS004G021082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08AtanDown ^ 2) 4 q11EdgeS004G021082P08AtanP4 q11EdgeS004G021082P08AtanP5 q11EdgeS004G021082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e3ab612bc5e9817e : q11EdgeS004G021082P08AtanP6 = N3.frac (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanP6_exact : (q11EdgeS004G021082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P08AtanP6 = N3.frac (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3ab612bc5e9817e
  have hBridge2 : q11EdgeS004G021082P08AtanP5 = N3.frac (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_836c0ab9b650f4cc
  have hBridge3 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139600293411 : Int) * (139600293411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19488241920437290014921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P08AtanDown ^ 2) = (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanDown) := pow_two q11EdgeS004G021082P08AtanDown
  have hBridge10 : (q11EdgeS004G021082P08AtanDown ^ 2) = N3.frac (19488241920437290014921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2811015956521562393745679017785243257798866191477628528777983124013397737997432713453722427709728863932879018601 : Int) * (19488241920437290014921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P08AtanP5 * (q11EdgeS004G021082P08AtanDown ^ 2)) = N3.frac (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P08AtanP5 * (q11EdgeS004G021082P08AtanDown ^ 2)) = q11EdgeS004G021082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P08AtanDown ^ 2) 5 q11EdgeS004G021082P08AtanP5 q11EdgeS004G021082P08AtanP6 q11EdgeS004G021082P08AtanP5_exact hBridge19
def q11EdgeS004G021082P08AtanSeries : QI := ⟨((2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461 : Rat) / (5005 * 2 ^ 520)), ((2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G021082P08AtanShifted : QI := ⟨((1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G021082P08AtanPositive : QI := ⟨((1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G021082P08AtanValue : QI := ⟨((220178635233 : Rat) / 274877906944), ((880714540935 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0a67d2dbd2c2ce27 : q11EdgeS004G021082P08AtanSeries.lo = N3.frac (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83aa2f193e2a2ce1 : q11EdgeS004G021082P08AtanSeries.hi = N3.frac (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanSeries_exact : atser q11EdgeS004G021082P08AtanRatio = q11EdgeS004G021082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P08AtanRatio q11EdgeS004G021082P08AtanDown q11EdgeS004G021082P08AtanUp q11EdgeS004G021082P08AtanH0 q11EdgeS004G021082P08AtanP6 q11EdgeS004G021082P08AtanSeries
    q11EdgeS004G021082P08AtanDown_exact q11EdgeS004G021082P08AtanUp_exact q11EdgeS004G021082P08AtanH0_exact q11EdgeS004G021082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P08AtanDown = N3.frac (139600293411) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P08AtanUp = N3.frac (34900073353) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G021082P08AtanH0 = N3.frac (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_59b986348646320c
  have hBridge7 : q11EdgeS004G021082P08AtanP6 = N3.frac (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3ab612bc5e9817e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (139600293411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139600293411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (139600293411 : Int) * (988875200612256783974549949730988936466955636462540092544719181797289108997425603336211668488697494526853508337388311896997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (138047268152332533885722415739121356049981844556090847029593891417501409940435374269378849402224033173169316382514143122262763209786767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanH0) = N3.frac (138047268152332533885722415739121356049981844556090847029593891417501409940435374269378849402224033173169316382514143122262763209786767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (139600293411 : Int) * (54781759002901638835260570759686083668799816689801547883207151712837475957470849948960986395662779435786888635354540998706519126545521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7647549630375759581775127970691504450417949756119310855857684338805702859019588810354508075426503347047626687162275311430659041544238170447862131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanP6) = N3.frac (7647549630375759581775127970691504450417949756119310855857684338805702859019588810354508075426503347047626687162275311430659041544238170447862131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7647549630375759581775127970691504450417949756119310855857684338805702859019588810354508075426503347047626687162275311430659041544238170447862131 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7647549630375759581775127970691504450417949756119310855857684338805702859019588810354508075426503347047626687162275311430659041544238170447862131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanP6) / (13 : Rat)) = N3.frac (7647549630375759581775127970691504450417949756119310855857684338805702859019588810354508075426503347047626687162275311430659041544238170447862131) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((138047268152332533885722415739121356049981844556090847029593891417501409940435374269378849402224033173169316382514143122262763209786767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7647549630375759581775127970691504450417949756119310855857684338805702859019588810354508075426503347047626687162275311430659041544238170447862131 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanH0) - ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanP6) / (13 : Rat))) = N3.frac (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((138047268152332533885722415739121356049981844556090847029593891417501409940435374269378849402224033173169316382514143122262763209786767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7647549630375759581775127970691504450417949756119310855857684338805702859019588810354508075426503347047626687162275311430659041544238170447862131 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2169555788358992655787377725975220565377170737712497638881588005650426268148698680133285685842842897334437689182128688691228504852431632221123939762695320569331 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanH0) + ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanP6) / (13 : Rat))) = N3.frac (2169555788358992655787377725975220565377170737712497638881588005650426268148698680133285685842842897334437689182128688691228504852431632221123939762695320569331) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34900073353 : Int) * 1099511627776 - (139600293411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G021082P08AtanUp - q11EdgeS004G021082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2169555788358992655787377725975220565377170737712497638881588005650426268148698680133285685842842897334437689182128688691228504852431632221123939762695320569331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanH0) + ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P08AtanUp - q11EdgeS004G021082P08AtanDown)) = N3.frac (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082P08AtanSeries.lo = N3.frac (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a67d2dbd2c2ce27
  have hBridge52 : q11EdgeS004G021082P08AtanSeries.hi = N3.frac (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83aa2f193e2a2ce1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanH0) - ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanP6) / (13 : Rat))) = q11EdgeS004G021082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanH0) + ((q11EdgeS004G021082P08AtanDown * q11EdgeS004G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P08AtanUp - q11EdgeS004G021082P08AtanDown)) = q11EdgeS004G021082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9d1a46db2b82370f : q11EdgeS004G021082P08AtanShifted.lo = N3.frac (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_871f6c9c883144d0 : q11EdgeS004G021082P08AtanShifted.hi = N3.frac (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanShifted_exact : atanS q11EdgeS004G021082P08AtanReduced = q11EdgeS004G021082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P08AtanReduced q11EdgeS004G021082P08AtanRatio q11EdgeS004G021082P08AtanIndex q11EdgeS004G021082P08AtanSeries q11EdgeS004G021082P08AtanShifted
    q11EdgeS004G021082P08AtanIndex_exact q11EdgeS004G021082P08AtanRatio_exact q11EdgeS004G021082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P08AtanSeries.lo = N3.frac (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a67d2dbd2c2ce27
  have hBridge9 : q11EdgeS004G021082P08AtanSeries.hi = N3.frac (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83aa2f193e2a2ce1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2169555788353104042571988391097253716839738279285675817569376136291415851207818288931840602458869926116359281604902016142113552862630024759134876371450466728461 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G021082P08AtanSeries.lo) = N3.frac (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2169555788374617007281709267093285459512285535072769372585626186260476348731623665686078612771545029380270466497783622481491145000023349339398777630653302900211 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G021082P08AtanSeries.hi) = N3.frac (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P08AtanShifted.lo = N3.frac (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d1a46db2b82370f
  have hBridge21 : q11EdgeS004G021082P08AtanShifted.hi = N3.frac (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_871f6c9c883144d0
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G021082P08AtanSeries.lo) = q11EdgeS004G021082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G021082P08AtanSeries.hi) = q11EdgeS004G021082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_57c9505e22c83cf1 : q11EdgeS004G021082P08AtanPositive.lo = N3.frac (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b0201ca52c974a0 : q11EdgeS004G021082P08AtanPositive.hi = N3.frac (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P08AtanPositive_exact : atanP q11EdgeS004G021082P08AtanMagnitude = q11EdgeS004G021082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P08AtanMagnitude q11EdgeS004G021082P08AtanReduced q11EdgeS004G021082P08AtanShifted q11EdgeS004G021082P08AtanPositive
    q11EdgeS004G021082P08AtanReduced_exact q11EdgeS004G021082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P08AtanMagnitude = N3.frac (1170541948594769246039) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (1170541948594769246039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35978801069769246038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P08AtanShifted.lo = N3.frac (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d1a46db2b82370f
  have hBridge24 : q11EdgeS004G021082P08AtanShifted.hi = N3.frac (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_871f6c9c883144d0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1261173421428531163487703990203142827186412456829159190128345872022487789628730682177180847196071070744211133689939524073404431795033308303569908425352603417579475071059838339 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P08AtanShifted.hi) = N3.frac (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1261173421426479527294724174515914758502379114225781395715497703476987118307737733496222115341715474436995644264887177237008378847354694123243275064091986440565794946224011901 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P08AtanShifted.lo) = N3.frac (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P08AtanPositive.lo = N3.frac (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57c9505e22c83cf1
  have hBridge46 : q11EdgeS004G021082P08AtanPositive.hi = N3.frac (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b0201ca52c974a0
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P08AtanShifted.hi) = q11EdgeS004G021082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P08AtanShifted.lo) = q11EdgeS004G021082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P08AtanValue_exact : atanI q11EdgeS004G021082P08AtanArgument = q11EdgeS004G021082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P08AtanArgument q11EdgeS004G021082P08AtanMagnitude q11EdgeS004G021082P08AtanPositive q11EdgeS004G021082P08AtanValue
    q11EdgeS004G021082P08AtanMagnitude_exact q11EdgeS004G021082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P08AtanArgument = N3.frac (1170541948594769246039) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (1170541948594769246039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170541948594769246039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P08AtanPositive.lo = N3.frac (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57c9505e22c83cf1
  have hBridge10 : q11EdgeS004G021082P08AtanPositive.hi = N3.frac (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b0201ca52c974a0
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (880714540932 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1192148991609292834332669901697765695983173507786997474327090349336916075039605865131790542808290194579902332695763728920025930693639511321956029979805739215890961025441202176 rfl
  have hInt13 : (1312312465067079606509292524004123668027968966941054871859185497607803005280680612557108702548360857198752958087599708638843258811603591186108288461160168153918849343623051901 : Int) * 1099511627776 < ((880714540932 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 446183007642726171608931541564447679701255836257556452809296980395198890060933749587286138400824836074116452710080086620087306207576127901234898078676948784109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P08AtanPositive.lo) = N3.frac (880714540932) 1099511627776 := root129_rdn_cert (880714540932 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((880714540935 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171282852259473049301540065698267783899858791918391216698598234386116006026392829661180548050416938591674481992965898851704326842683823924280993598607220086401430671016853503 rfl
  have hInt17 : (1312312465069131242710463999687611831741710316760743733150455812873526446237355497886728009228219151579563830918697630628509405686311424444135488006926863327048484108751291779 : Int) * 1099511627776 ≤ (880714540935 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1467049146992545956640061377563945591784570552126162710437789095345998959074146785057896133158698092062344303412877916688408910058531815298909934459875467913598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G021082P08AtanPositive.hi) = N3.frac (880714540935) 1099511627776 := root129_rup_cert (880714540935 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P08AtanValue.lo = N3.frac (220178635233) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G021082P08AtanValue.hi = N3.frac (880714540935) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (880714540932 : Int) * 274877906944 = (220178635233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P08AtanPositive.lo) = q11EdgeS004G021082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (880714540935 : Int) * 1099511627776 = (880714540935 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P08AtanPositive.hi) = q11EdgeS004G021082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P08 : EV := ⟨⟨((-92540640381 : Rat) / 1099511627776), ((-92540640375 : Rat) / 1099511627776)⟩, ⟨((263040832371 : Rat) / 2199023255552), ((263040832377 : Rat) / 2199023255552)⟩, ⟨((220178635233 : Rat) / 274877906944), ((880714540935 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082P08AtU_exact : edge q11EdgeS004G021082P08U q11EdgeS004G021082Y = q11EdgeS004G021082P08 := by
  refine q11Edge082_exact q11EdgeS004G021082P08U q11EdgeS004G021082Y q11EdgeS004G021082P08LogArgument q11EdgeS004G021082P08AtanArgument q11EdgeS004G021082P08LogValue q11EdgeS004G021082P08AtanValue q11EdgeS004G021082P08
    q11EdgeS004G021082P08LogArgument_exact q11EdgeS004G021082P08AtanArgument_exact q11EdgeS004G021082P08LogValue_exact q11EdgeS004G021082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P08U = N3.frac (1170541948594769246039) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (1170541948594769246039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170541948594769246039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P08LogValue.lo = N3.frac (263040832371) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082P08LogValue.hi = N3.frac (263040832377) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (263040832371 : Int) * (2199023255552 : Int) = (263040832371 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.lo) = N3.frac (263040832371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (263040832377 : Int) * (2199023255552 : Int) = (263040832377 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.hi) = N3.frac (263040832377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P08AtanValue.lo = N3.frac (220178635233) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G021082P08AtanValue.hi = N3.frac (880714540935) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((263040832371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1935982423181 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1935982423181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1170541948594769246039 : Int) * (-1935982423181 : Int) * (3180602487052744394355884687360000 : Int) = (-2266148638075510902768119606030059 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2266148638075510902768119606030059) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (220178635233 : Int) * (1242422846504978279045267456 : Int) = (780645516899097942963515625 : Int) * 289274111042026961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.lo) = N3.frac (780645516899097942963515625) (1242422846504978279045267456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2266148638075510902768119606030059 : Int) * 1242422846504978279045267456 + (780645516899097942963515625 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (-267696114813820168781519606030059 : Int) * 3180602487052744394355884687360000 * 1242422846504978279045267456 := rfl
  have hBridge57 : ((q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.lo)) = N3.frac (-267696114813820168781519606030059) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((263040832377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1935982423175 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1935982423175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (127224099482109775774235387494400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1170541948594769246039 : Int) * (-1935982423175 : Int) * (127224099482109775774235387494400 : Int) = (-90645945522739506043062039622153 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.hi) - (1 : Rat))) = N3.frac (-90645945522739506043062039622153) (127224099482109775774235387494400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (880714540935 : Int) * (4969691386019913116181069824 : Int) = (3122582067607028301362109375 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.hi) = N3.frac (3122582067607028301362109375) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (127224099482109775774235387494400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (127224099482109775774235387494400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-90645945522739506043062039622153 : Int) * 4969691386019913116181069824 + (3122582067607028301362109375 : Int) * 127224099482109775774235387494400) * (127224099482109775774235387494400 : Int) = (-10707844591999581528192039622153 : Int) * 127224099482109775774235387494400 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.hi)) = N3.frac (-10707844591999581528192039622153) (127224099482109775774235387494400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-92540640381 : Int) * 3180602487052744394355884687360000 ≤ (-267696114813820168781519606030059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1007826619293890451117980008841216 rfl
  have hInt80 : (-267696114813820168781519606030059 : Int) * 1099511627776 < ((-92540640381 : Int)+1) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172775867758853943237904678518783 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.lo))) = N3.frac (-92540640381) 1099511627776 := root129_rdn_cert (-92540640381 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (127224099482109775774235387494400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-92540640375 : Int)-1) * 127224099482109775774235387494400 < (-10707844591999581528192039622153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12470132904262841213345094172671 rfl
  have hInt84 : (-10707844591999581528192039622153 : Int) * 1099511627776 ≤ (-92540640375 : Int) * 127224099482109775774235387494400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114753966577846934560890293321728 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.hi))) = N3.frac (-92540640375) 1099511627776 := root129_rup_cert (-92540640375 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P08.g.lo = N3.frac (-92540640381) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-92540640381 : Int) * 1099511627776 = (-92540640381 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.lo))) = q11EdgeS004G021082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P08.g.hi = N3.frac (-92540640375) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-92540640375 : Int) * 1099511627776 = (-92540640375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P08AtanValue.hi))) = q11EdgeS004G021082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P08.l.lo = N3.frac (263040832371) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (263040832371 : Int) * 2199023255552 = (263040832371 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.lo) = q11EdgeS004G021082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P08.l.hi = N3.frac (263040832377) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (263040832377 : Int) * 2199023255552 = (263040832377 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P08LogValue.hi) = q11EdgeS004G021082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P08.a.lo = N3.frac (220178635233) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (220178635233 : Int) * 274877906944 = (220178635233 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G021082P08AtanValue.lo = q11EdgeS004G021082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P08.a.hi = N3.frac (880714540935) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (880714540935 : Int) * 1099511627776 = (880714540935 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082P08AtanValue.hi = q11EdgeS004G021082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P08_exact : edge (q11EdgeS004G021082X - pinnedEdge 8) q11EdgeS004G021082Y = q11EdgeS004G021082P08 := by
  rw [q11EdgeS004G021082P08U_exact]
  exact q11EdgeS004G021082P08AtU_exact

end Li2Lean.P0.Q11Data
end
