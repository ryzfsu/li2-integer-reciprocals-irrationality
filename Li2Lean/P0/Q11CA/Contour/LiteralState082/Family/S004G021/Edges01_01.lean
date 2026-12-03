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
def q11EdgeS004G021082P01U : Rat := ((1218058092201818600207 : Rat) / 723185277605067402500)
def q11EdgeS004G021082P01LogArgument : Rat := ((1805473899908792750643635447477512900442849 : Rat) / 522996945744718403527372546568097006250000)
def q11EdgeS004G021082P01AtanArgument : Rat := ((1218058092201818600207 : Rat) / 567281573762500000000)
theorem q11EdgeS004G021082P01U_exact : q11EdgeS004G021082X - pinnedEdge 1 = q11EdgeS004G021082P01U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (12 : Int) * 1446370555210134805000) * (723185277605067402500 : Int) = (1218058092201818600207 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 1) = N3.frac (1218058092201818600207) (723185277605067402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P01U = N3.frac (1218058092201818600207) (723185277605067402500) := rfl
  have hInt9 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1218058092201818600207 : Int) * 723185277605067402500 = (1218058092201818600207 : Int) * 723185277605067402500 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 1) = q11EdgeS004G021082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P01LogArgument_exact : q11EdgeS004G021082P01U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P01LogArgument := by
  have hBridge1 : q11EdgeS004G021082P01U = N3.frac (1218058092201818600207) (723185277605067402500) := rfl
  have hInt2 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1218058092201818600207 : Int) * (1218058092201818600207 : Int) * (522996945744718403527372546568097006250000 : Int) = (1483665515978334022237229197477512900442849 : Int) * 723185277605067402500 * 723185277605067402500 := rfl
  have hBridge6 : (q11EdgeS004G021082P01U * q11EdgeS004G021082P01U) = N3.frac (1483665515978334022237229197477512900442849) (522996945744718403527372546568097006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01U ^ 2) = (q11EdgeS004G021082P01U * q11EdgeS004G021082P01U) := pow_two q11EdgeS004G021082P01U
  have hBridge8 : (q11EdgeS004G021082P01U ^ 2) = N3.frac (1483665515978334022237229197477512900442849) (522996945744718403527372546568097006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt10 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226912629505000000 : Int) * (226912629505000000 : Int) * (83679511319154944564379607450895521 : Int) = (51489341428873396545025000000000000 : Int) * 289274111042026961 * 289274111042026961 := rfl
  have hBridge14 : (q11EdgeS004G021082Y * q11EdgeS004G021082Y) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G021082Y ^ 2) = (q11EdgeS004G021082Y * q11EdgeS004G021082Y) := pow_two q11EdgeS004G021082Y
  have hBridge16 : (q11EdgeS004G021082Y ^ 2) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := hBridge15.trans hBridge14
  have hInt17 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1483665515978334022237229197477512900442849 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 522996945744718403527372546568097006250000) * (522996945744718403527372546568097006250000 : Int) = (1805473899908792750643635447477512900442849 : Int) * 522996945744718403527372546568097006250000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P01U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (1805473899908792750643635447477512900442849) (522996945744718403527372546568097006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P01LogArgument = N3.frac (1805473899908792750643635447477512900442849) (522996945744718403527372546568097006250000) := rfl
  have hInt23 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1805473899908792750643635447477512900442849 : Int) * 522996945744718403527372546568097006250000 = (1805473899908792750643635447477512900442849 : Int) * 522996945744718403527372546568097006250000 := rfl
  have hBridge26 : ((q11EdgeS004G021082P01U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P01AtanArgument_exact : q11EdgeS004G021082P01U / q11EdgeS004G021082Y = q11EdgeS004G021082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P01U = N3.frac (1218058092201818600207) (723185277605067402500) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1218058092201818600207 : Int) * 289274111042026961 * (567281573762500000000 : Int) = (1218058092201818600207 : Int) * 723185277605067402500 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P01U / q11EdgeS004G021082Y) = N3.frac (1218058092201818600207) (567281573762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P01AtanArgument = N3.frac (1218058092201818600207) (567281573762500000000) := rfl
  have hInt10 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1218058092201818600207 : Int) * 567281573762500000000 = (1218058092201818600207 : Int) * 567281573762500000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P01U / q11EdgeS004G021082Y) = q11EdgeS004G021082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P01LogK : Int := 2
def q11EdgeS004G021082P01LogDown : Rat := ((14826953421 : Rat) / 17179869184)
def q11EdgeS004G021082P01LogUp : Rat := ((948925018945 : Rat) / 1099511627776)
def q11EdgeS004G021082P01LogY : Rat := ((-2352915763 : Rat) / 32006822605)
theorem q11EdgeS004G021082P01LogK_exact : logRed q11EdgeS004G021082P01LogArgument = q11EdgeS004G021082P01LogK := by
  have hBridge1 : q11EdgeS004G021082P01LogArgument = N3.frac (1805473899908792750643635447477512900442849) (522996945744718403527372546568097006250000) := rfl
  have hInt2 : (522996945744718403527372546568097006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-53731299218932021079361729677088671940351 : Int) * 1805473899908792750643635447477512900442849 + (185489531319985049417975143902991686789442 : Int) * 522996945744718403527372546568097006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P01LogArgument.num = (1805473899908792750643635447477512900442849 : Int) ∧ q11EdgeS004G021082P01LogArgument.den = (522996945744718403527372546568097006250000 : Nat) := N3.canonical hInt2 (-53731299218932021079361729677088671940351) (185489531319985049417975143902991686789442) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1805473899908792750643635447477512900442849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1805473899908792750643635447477512900442849 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1805473899908792750643635447477512900442849 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 522996945744718403527372546568097006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (522996945744718403527372546568097006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 522996945744718403527372546568097006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1805473899908792750643635447477512900442849 : Int) * 1 * (2091987782978873614109490186272388025000000 : Int) = (1805473899908792750643635447477512900442849 : Int) * 522996945744718403527372546568097006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P01LogArgument / pow2z (2 : Int)) = N3.frac (1805473899908792750643635447477512900442849) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1805473899908792750643635447477512900442849 : Int) * 3 ≤ (4 : Int) * 2091987782978873614109490186272388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2951529432189116204507054402657013398671453 rfl
  have hBridge42 : (q11EdgeS004G021082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt45 : (2 : Int) * 2091987782978873614109490186272388025000000 ≤ (1805473899908792750643635447477512900442849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1232446133768631023711925969887762651328547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1805473899908792750643635447477512900442849 : Int) - (Nat.log2 522996945744718403527372546568097006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G021082P01LogDown_exact : rdn (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK) = q11EdgeS004G021082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogArgument = N3.frac (1805473899908792750643635447477512900442849) (522996945744718403527372546568097006250000) := rfl
  have hInt10 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1805473899908792750643635447477512900442849 : Int) * 1 * (2091987782978873614109490186272388025000000 : Int) = (1805473899908792750643635447477512900442849 : Int) * 522996945744718403527372546568097006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK) = N3.frac (1805473899908792750643635447477512900442849) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2091987782978873614109490186272388025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (948925018944 : Int) * 2091987782978873614109490186272388025000000 ≤ (1805473899908792750643635447477512900442849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1955410174582361851626466954712189648973824 rfl
  have hInt18 : (1805473899908792750643635447477512900442849 : Int) * 1099511627776 < ((948925018944 : Int)+1) * 2091987782978873614109490186272388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136577608396511762483023231560198376026175 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK)) = N3.frac (948925018944) 1099511627776 := root129_rdn_cert (948925018944 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P01LogDown = N3.frac (14826953421) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (948925018944 : Int) * 17179869184 = (14826953421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK)) = q11EdgeS004G021082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P01LogUp_exact : rup (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK) = q11EdgeS004G021082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogArgument = N3.frac (1805473899908792750643635447477512900442849) (522996945744718403527372546568097006250000) := rfl
  have hInt10 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1805473899908792750643635447477512900442849 : Int) * 1 * (2091987782978873614109490186272388025000000 : Int) = (1805473899908792750643635447477512900442849 : Int) * 522996945744718403527372546568097006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK) = N3.frac (1805473899908792750643635447477512900442849) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2091987782978873614109490186272388025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((948925018945 : Int)-1) * 2091987782978873614109490186272388025000000 < (1805473899908792750643635447477512900442849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1955410174582361851626466954712189648973823 rfl
  have hInt18 : (1805473899908792750643635447477512900442849 : Int) * 1099511627776 ≤ (948925018945 : Int) * 2091987782978873614109490186272388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136577608396511762483023231560198376026176 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK)) = N3.frac (948925018945) 1099511627776 := root129_rup_cert (948925018945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P01LogUp = N3.frac (948925018945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (948925018945 : Int) * 1099511627776 = (948925018945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P01LogArgument / pow2z q11EdgeS004G021082P01LogK)) = q11EdgeS004G021082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P01LogY_exact : logCoordinate q11EdgeS004G021082P01LogDown = q11EdgeS004G021082P01LogY := by
  have hBridge1 : q11EdgeS004G021082P01LogDown = N3.frac (14826953421) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((14826953421 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-2352915763 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P01LogDown - (1 : Rat)) = N3.frac (-2352915763) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((14826953421 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (32006822605 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P01LogDown + (1 : Rat)) = N3.frac (32006822605) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2352915763 : Int) * 17179869184 * (32006822605 : Int) = (-2352915763 : Int) * 17179869184 * (32006822605 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P01LogDown - (1 : Rat)) / (q11EdgeS004G021082P01LogDown + (1 : Rat))) = N3.frac (-2352915763) (32006822605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P01LogDown = ((q11EdgeS004G021082P01LogDown - (1 : Rat)) / (q11EdgeS004G021082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P01LogDown = N3.frac (-2352915763) (32006822605) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt23 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2352915763 : Int) * 32006822605 = (-2352915763 : Int) * 32006822605 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P01LogDown = q11EdgeS004G021082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P01LogH0 : Rat := ((71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492 : Rat) / 71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375)
def q11EdgeS004G021082P01LogH1 : Rat := ((23204443450871569906867680331390585566590886337170230572491798411432184038583503556693 : Rat) / 69387469906125354900505397134082713886796674800902921211851282976785214841862399609375)
def q11EdgeS004G021082P01LogH2 : Rat := ((13598974805034476283680729572433572475626429949408981555069824672 : Rat) / 67732316073900358438781268963304898572200944528791814646822234375)
def q11EdgeS004G021082P01LogH3 : Rat := ((9485110880743773106484051232014960283788413 : Rat) / 66116643926366206316445103045572624153939375)
def q11EdgeS004G021082P01LogH4 : Rat := ((1028966321748844881436 : Rat) / 9219930239411450874225)
def q11EdgeS004G021082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P01LogP1 : Rat := ((5536212587773872169 : Rat) / 1024436693267938986025)
def q11EdgeS004G021082P01LogP2 : Rat := ((30649649817025874255092460539952764561 : Rat) / 1049470538513749306610239730882105145300625)
def q11EdgeS004G021082P01LogP3 : Rat := ((169682977127879802938714395328996973281655886375367402809 : Rat) / 1075116128157148546647321729576268231304776897282409756298765625)
def q11EdgeS004G021082P01LogP4 : Rat := ((939401033906314207204719958489962532751580370661860910881608077066697522721 : Rat) / 1101388411208338966674688843398138315663439282554014622410337825028336743521625390625)
def q11EdgeS004G021082P01LogP5 : Rat := ((5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849 : Rat) / 1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625)
def q11EdgeS004G021082P01LogP6 : Rat := ((28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481 : Rat) / 1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625)
theorem q11EdgeS004G021082P01LogH6_exact : hsum (q11EdgeS004G021082P01LogY ^ 2) 6 0 = q11EdgeS004G021082P01LogH6 := by
  have hBridge1 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt2 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge6 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge8 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P01LogH5_exact : hsum (q11EdgeS004G021082P01LogY ^ 2) 5 1 = q11EdgeS004G021082P01LogH5 := by
  have hBridge1 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt2 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge6 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge8 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5536212587773872169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1024436693267938986025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH6)) = q11EdgeS004G021082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 5 0 q11EdgeS004G021082P01LogH6 q11EdgeS004G021082P01LogH5 q11EdgeS004G021082P01LogH6_exact hBridge32
theorem q11EdgeS004G021082P01LogH4_exact : hsum (q11EdgeS004G021082P01LogY ^ 2) 4 2 = q11EdgeS004G021082P01LogH4 := by
  have hBridge1 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt2 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge6 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge8 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogH4 = N3.frac (1028966321748844881436) (9219930239411450874225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5536212587773872169 : Int) * (1 : Int) * (1024436693267938986025 : Int) = (503292053433988379 : Int) * 1024436693267938986025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH5) = N3.frac (503292053433988379) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9219930239411450874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1024436693267938986025 + (503292053433988379 : Int) * 9) * (9219930239411450874225 : Int) = (1028966321748844881436 : Int) * 9 * 1024436693267938986025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH5)) = N3.frac (1028966321748844881436) (9219930239411450874225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9219930239411450874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9219930239411450874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1028966321748844881436 : Int) * 9219930239411450874225 = (1028966321748844881436 : Int) * 9219930239411450874225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH5)) = q11EdgeS004G021082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 4 1 q11EdgeS004G021082P01LogH5 q11EdgeS004G021082P01LogH4 q11EdgeS004G021082P01LogH5_exact hBridge32
theorem q11EdgeS004G021082P01LogH3_exact : hsum (q11EdgeS004G021082P01LogY ^ 2) 3 3 = q11EdgeS004G021082P01LogH3 := by
  have hBridge1 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt2 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge6 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge8 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogH3 = N3.frac (9485110880743773106484051232014960283788413) (66116643926366206316445103045572624153939375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P01LogH4 = N3.frac (1028966321748844881436) (9219930239411450874225) := rfl
  have hInt19 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9219930239411450874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9445234846623743759492157577938946307705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5536212587773872169 : Int) * (1028966321748844881436 : Int) * (9445234846623743759492157577938946307705625 : Int) = (5696576302861335284556236296573425154684 : Int) * 1024436693267938986025 * 9219930239411450874225 := rfl
  have hBridge23 : ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH4) = N3.frac (5696576302861335284556236296573425154684) (9445234846623743759492157577938946307705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9445234846623743759492157577938946307705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66116643926366206316445103045572624153939375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9445234846623743759492157577938946307705625 + (5696576302861335284556236296573425154684 : Int) * 7) * (66116643926366206316445103045572624153939375 : Int) = (9485110880743773106484051232014960283788413 : Int) * 7 * 9445234846623743759492157577938946307705625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH4)) = N3.frac (9485110880743773106484051232014960283788413) (66116643926366206316445103045572624153939375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66116643926366206316445103045572624153939375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66116643926366206316445103045572624153939375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9485110880743773106484051232014960283788413 : Int) * 66116643926366206316445103045572624153939375 = (9485110880743773106484051232014960283788413 : Int) * 66116643926366206316445103045572624153939375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH4)) = q11EdgeS004G021082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 3 2 q11EdgeS004G021082P01LogH4 q11EdgeS004G021082P01LogH3 q11EdgeS004G021082P01LogH4_exact hBridge32
theorem q11EdgeS004G021082P01LogH2_exact : hsum (q11EdgeS004G021082P01LogY ^ 2) 2 4 = q11EdgeS004G021082P01LogH2 := by
  have hBridge1 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt2 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge6 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge8 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogH2 = N3.frac (13598974805034476283680729572433572475626429949408981555069824672) (67732316073900358438781268963304898572200944528791814646822234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P01LogH3 = N3.frac (9485110880743773106484051232014960283788413) (66116643926366206316445103045572624153939375) := rfl
  have hInt19 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66116643926366206316445103045572624153939375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67732316073900358438781268963304898572200944528791814646822234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5536212587773872169 : Int) * (9485110880743773106484051232014960283788413 : Int) * (67732316073900358438781268963304898572200944528791814646822234375 : Int) = (52511590254404595924475779772592761186241043650618625705377797 : Int) * 1024436693267938986025 * 66116643926366206316445103045572624153939375 := rfl
  have hBridge23 : ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH3) = N3.frac (52511590254404595924475779772592761186241043650618625705377797) (67732316073900358438781268963304898572200944528791814646822234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67732316073900358438781268963304898572200944528791814646822234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67732316073900358438781268963304898572200944528791814646822234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67732316073900358438781268963304898572200944528791814646822234375 + (52511590254404595924475779772592761186241043650618625705377797 : Int) * 5) * (67732316073900358438781268963304898572200944528791814646822234375 : Int) = (13598974805034476283680729572433572475626429949408981555069824672 : Int) * 5 * 67732316073900358438781268963304898572200944528791814646822234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH3)) = N3.frac (13598974805034476283680729572433572475626429949408981555069824672) (67732316073900358438781268963304898572200944528791814646822234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67732316073900358438781268963304898572200944528791814646822234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67732316073900358438781268963304898572200944528791814646822234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13598974805034476283680729572433572475626429949408981555069824672 : Int) * 67732316073900358438781268963304898572200944528791814646822234375 = (13598974805034476283680729572433572475626429949408981555069824672 : Int) * 67732316073900358438781268963304898572200944528791814646822234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH3)) = q11EdgeS004G021082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 2 3 q11EdgeS004G021082P01LogH3 q11EdgeS004G021082P01LogH2 q11EdgeS004G021082P01LogH3_exact hBridge32
theorem q11EdgeS004G021082P01LogH1_exact : hsum (q11EdgeS004G021082P01LogY ^ 2) 1 5 = q11EdgeS004G021082P01LogH1 := by
  have hBridge1 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt2 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge6 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge8 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogH1 = N3.frac (23204443450871569906867680331390585566590886337170230572491798411432184038583503556693) (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P01LogH2 = N3.frac (13598974805034476283680729572433572475626429949408981555069824672) (67732316073900358438781268963304898572200944528791814646822234375) := rfl
  have hInt19 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67732316073900358438781268963304898572200944528791814646822234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5536212587773872169 : Int) * (13598974805034476283680729572433572475626429949408981555069824672 : Int) * (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) = (75286815496451606699214620029680937658661403535923501874704085837112424629370353568 : Int) * 1024436693267938986025 * 67732316073900358438781268963304898572200944528791814646822234375 := rfl
  have hBridge23 : ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH2) = N3.frac (75286815496451606699214620029680937658661403535923501874704085837112424629370353568) (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 + (75286815496451606699214620029680937658661403535923501874704085837112424629370353568 : Int) * 3) * (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) = (23204443450871569906867680331390585566590886337170230572491798411432184038583503556693 : Int) * 3 * 69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH2)) = N3.frac (23204443450871569906867680331390585566590886337170230572491798411432184038583503556693) (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23204443450871569906867680331390585566590886337170230572491798411432184038583503556693 : Int) * 69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 = (23204443450871569906867680331390585566590886337170230572491798411432184038583503556693 : Int) * 69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH2)) = q11EdgeS004G021082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 1 4 q11EdgeS004G021082P01LogH2 q11EdgeS004G021082P01LogH1 q11EdgeS004G021082P01LogH2_exact hBridge32
theorem q11EdgeS004G021082P01LogH0_exact : hsum (q11EdgeS004G021082P01LogY ^ 2) 0 6 = q11EdgeS004G021082P01LogH0 := by
  have hBridge1 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt2 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge6 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge8 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P01LogH0 = N3.frac (71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492) (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P01LogH1 = N3.frac (23204443450871569906867680331390585566590886337170230572491798411432184038583503556693) (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375) := rfl
  have hInt19 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5536212587773872169 : Int) * (23204443450871569906867680331390585566590886337170230572491798411432184038583503556693 : Int) * (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) = (128464731925002174422615096338399710801112862857925939602499701975001801742672264699468850279828226377117 : Int) * 1024436693267938986025 * 69387469906125354900505397134082713886796674800902921211851282976785214841862399609375 := rfl
  have hBridge23 : ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH1) = N3.frac (128464731925002174422615096338399710801112862857925939602499701975001801742672264699468850279828226377117) (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 + (128464731925002174422615096338399710801112862857925939602499701975001801742672264699468850279828226377117 : Int) * 1) * (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) = (71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492 : Int) * 1 * 71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH1)) = N3.frac (71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492) (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492 : Int) * 71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 = (71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492 : Int) * 71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P01LogY ^ 2) * q11EdgeS004G021082P01LogH1)) = q11EdgeS004G021082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 0 5 q11EdgeS004G021082P01LogH1 q11EdgeS004G021082P01LogH0 q11EdgeS004G021082P01LogH1_exact hBridge32
theorem q11EdgeS004G021082P01LogP0_exact : (q11EdgeS004G021082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P01LogP0 := by
  have hBridge1 : q11EdgeS004G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P01LogP1_exact : (q11EdgeS004G021082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P01LogP1 := by
  have hBridge1 : q11EdgeS004G021082P01LogP1 = N3.frac (5536212587773872169) (1024436693267938986025) := rfl
  have hBridge2 : q11EdgeS004G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt4 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge8 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge10 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5536212587773872169 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 1 * 1024436693267938986025 := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogP0 * (q11EdgeS004G021082P01LogY ^ 2)) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5536212587773872169 : Int) * 1024436693267938986025 = (5536212587773872169 : Int) * 1024436693267938986025 := rfl
  have hBridge19 : (q11EdgeS004G021082P01LogP0 * (q11EdgeS004G021082P01LogY ^ 2)) = q11EdgeS004G021082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 0 q11EdgeS004G021082P01LogP0 q11EdgeS004G021082P01LogP1 q11EdgeS004G021082P01LogP0_exact hBridge19
theorem q11EdgeS004G021082P01LogP2_exact : (q11EdgeS004G021082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P01LogP2 := by
  have hBridge1 : q11EdgeS004G021082P01LogP2 = N3.frac (30649649817025874255092460539952764561) (1049470538513749306610239730882105145300625) := rfl
  have hBridge2 : q11EdgeS004G021082P01LogP1 = N3.frac (5536212587773872169) (1024436693267938986025) := rfl
  have hBridge3 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt4 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge8 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge10 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge9.trans hBridge8
  have hInt11 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1049470538513749306610239730882105145300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5536212587773872169 : Int) * (5536212587773872169 : Int) * (1049470538513749306610239730882105145300625 : Int) = (30649649817025874255092460539952764561 : Int) * 1024436693267938986025 * 1024436693267938986025 := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogP1 * (q11EdgeS004G021082P01LogY ^ 2)) = N3.frac (30649649817025874255092460539952764561) (1049470538513749306610239730882105145300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1049470538513749306610239730882105145300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049470538513749306610239730882105145300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30649649817025874255092460539952764561 : Int) * 1049470538513749306610239730882105145300625 = (30649649817025874255092460539952764561 : Int) * 1049470538513749306610239730882105145300625 := rfl
  have hBridge19 : (q11EdgeS004G021082P01LogP1 * (q11EdgeS004G021082P01LogY ^ 2)) = q11EdgeS004G021082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 1 q11EdgeS004G021082P01LogP1 q11EdgeS004G021082P01LogP2 q11EdgeS004G021082P01LogP1_exact hBridge19
theorem q11EdgeS004G021082P01LogP3_exact : (q11EdgeS004G021082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P01LogP3 := by
  have hBridge1 : q11EdgeS004G021082P01LogP3 = N3.frac (169682977127879802938714395328996973281655886375367402809) (1075116128157148546647321729576268231304776897282409756298765625) := rfl
  have hBridge2 : q11EdgeS004G021082P01LogP2 = N3.frac (30649649817025874255092460539952764561) (1049470538513749306610239730882105145300625) := rfl
  have hBridge3 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt4 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge8 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge10 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge9.trans hBridge8
  have hInt11 : (1049470538513749306610239730882105145300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1075116128157148546647321729576268231304776897282409756298765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30649649817025874255092460539952764561 : Int) * (5536212587773872169 : Int) * (1075116128157148546647321729576268231304776897282409756298765625 : Int) = (169682977127879802938714395328996973281655886375367402809 : Int) * 1049470538513749306610239730882105145300625 * 1024436693267938986025 := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogP2 * (q11EdgeS004G021082P01LogY ^ 2)) = N3.frac (169682977127879802938714395328996973281655886375367402809) (1075116128157148546647321729576268231304776897282409756298765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1075116128157148546647321729576268231304776897282409756298765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1075116128157148546647321729576268231304776897282409756298765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169682977127879802938714395328996973281655886375367402809 : Int) * 1075116128157148546647321729576268231304776897282409756298765625 = (169682977127879802938714395328996973281655886375367402809 : Int) * 1075116128157148546647321729576268231304776897282409756298765625 := rfl
  have hBridge19 : (q11EdgeS004G021082P01LogP2 * (q11EdgeS004G021082P01LogY ^ 2)) = q11EdgeS004G021082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 2 q11EdgeS004G021082P01LogP2 q11EdgeS004G021082P01LogP3 q11EdgeS004G021082P01LogP2_exact hBridge19
theorem q11EdgeS004G021082P01LogP4_exact : (q11EdgeS004G021082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P01LogP4 := by
  have hBridge1 : q11EdgeS004G021082P01LogP4 = N3.frac (939401033906314207204719958489962532751580370661860910881608077066697522721) (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625) := rfl
  have hBridge2 : q11EdgeS004G021082P01LogP3 = N3.frac (169682977127879802938714395328996973281655886375367402809) (1075116128157148546647321729576268231304776897282409756298765625) := rfl
  have hBridge3 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt4 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge8 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge10 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge9.trans hBridge8
  have hInt11 : (1075116128157148546647321729576268231304776897282409756298765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169682977127879802938714395328996973281655886375367402809 : Int) * (5536212587773872169 : Int) * (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 : Int) = (939401033906314207204719958489962532751580370661860910881608077066697522721 : Int) * 1075116128157148546647321729576268231304776897282409756298765625 * 1024436693267938986025 := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogP3 * (q11EdgeS004G021082P01LogY ^ 2)) = N3.frac (939401033906314207204719958489962532751580370661860910881608077066697522721) (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (939401033906314207204719958489962532751580370661860910881608077066697522721 : Int) * 1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 = (939401033906314207204719958489962532751580370661860910881608077066697522721 : Int) * 1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 := rfl
  have hBridge19 : (q11EdgeS004G021082P01LogP3 * (q11EdgeS004G021082P01LogY ^ 2)) = q11EdgeS004G021082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 3 q11EdgeS004G021082P01LogP3 q11EdgeS004G021082P01LogP4 q11EdgeS004G021082P01LogP3_exact hBridge19
theorem q11EdgeS004G021082P01LogP5_exact : (q11EdgeS004G021082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P01LogP5 := by
  have hBridge1 : q11EdgeS004G021082P01LogP5 = N3.frac (5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849) (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625) := rfl
  have hBridge2 : q11EdgeS004G021082P01LogP4 = N3.frac (939401033906314207204719958489962532751580370661860910881608077066697522721) (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625) := rfl
  have hBridge3 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt4 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge8 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge10 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge9.trans hBridge8
  have hInt11 : (1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (939401033906314207204719958489962532751580370661860910881608077066697522721 : Int) * (5536212587773872169 : Int) * (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 : Int) = (5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849 : Int) * 1101388411208338966674688843398138315663439282554014622410337825028336743521625390625 * 1024436693267938986025 := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogP4 * (q11EdgeS004G021082P01LogY ^ 2)) = N3.frac (5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849) (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849 : Int) * 1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 = (5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849 : Int) * 1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 := rfl
  have hBridge19 : (q11EdgeS004G021082P01LogP4 * (q11EdgeS004G021082P01LogY ^ 2)) = q11EdgeS004G021082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 4 q11EdgeS004G021082P01LogP4 q11EdgeS004G021082P01LogP5 q11EdgeS004G021082P01LogP4_exact hBridge19
theorem q11EdgeS004G021082P01LogP6_exact : (q11EdgeS004G021082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P01LogP6 := by
  have hBridge1 : q11EdgeS004G021082P01LogP6 = N3.frac (28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481) (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625) := rfl
  have hBridge2 : q11EdgeS004G021082P01LogP5 = N3.frac (5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849) (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625) := rfl
  have hBridge3 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hInt4 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge8 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge10 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge9.trans hBridge8
  have hInt11 : (1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5200723828879926808373618638327280148291916262149518935287962171737782608617243058802027051849 : Int) * (5536212587773872169 : Int) * (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 : Int) = (28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481 : Int) * 1128302701981899799162103533290096093187321035297490630187366320706491083139479503108142997948957041015625 * 1024436693267938986025 := rfl
  have hBridge15 : (q11EdgeS004G021082P01LogP5 * (q11EdgeS004G021082P01LogY ^ 2)) = N3.frac (28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481) (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481 : Int) * 1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 = (28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481 : Int) * 1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 := rfl
  have hBridge19 : (q11EdgeS004G021082P01LogP5 * (q11EdgeS004G021082P01LogY ^ 2)) = q11EdgeS004G021082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01LogY ^ 2) 5 q11EdgeS004G021082P01LogP5 q11EdgeS004G021082P01LogP6 q11EdgeS004G021082P01LogP5_exact hBridge19
def q11EdgeS004G021082P01LogPositive : QI := ⟨((681148971041 : Rat) / 549755813888), ((340574485521 : Rat) / 274877906944)⟩
theorem q11EdgeS004G021082P01LogPositive_exact : logPos q11EdgeS004G021082P01LogArgument q11EdgeS004G021082P01LogK = q11EdgeS004G021082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P01LogArgument q11EdgeS004G021082P01LogK q11EdgeS004G021082P01LogDown q11EdgeS004G021082P01LogUp q11EdgeS004G021082P01LogY q11EdgeS004G021082P01LogH0 q11EdgeS004G021082P01LogP6 q11EdgeS004G021082P01LogPositive
    q11EdgeS004G021082P01LogDown_exact q11EdgeS004G021082P01LogUp_exact q11EdgeS004G021082P01LogY_exact q11EdgeS004G021082P01LogH0_exact q11EdgeS004G021082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P01LogDown = N3.frac (14826953421) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G021082P01LogUp = N3.frac (948925018945) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P01LogY = N3.frac (-2352915763) (32006822605) := rfl
  have hBridge7 : q11EdgeS004G021082P01LogH0 = N3.frac (71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492) (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375) := rfl
  have hBridge8 : q11EdgeS004G021082P01LogP6 = N3.frac (28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481) (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (14826953421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14826953420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (32006822605 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32006822604 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2352915763 : Int) * 1 < (0 : Int) * 32006822605 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2352915762 rfl
  have hBridge16 : q11EdgeS004G021082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082P01LogY) = N3.frac (2352915763) (32006822605) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2352915763) (32006822605))
  have hInt18 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2352915763 : Int) * (71211534956784689521635137693614453581602338086599835641406577906483940039529880960512477721064121810361492 : Int) * (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 : Int) = (-167554743107244219772516245013980912276783948081616012353874752648053602425356700021503389388078089341351651254998396 : Int) * 32006822605 * 71083070224859687347212522597276053870801225223741909701804078204508938237787208695813008870784293583984375 := rfl
  have hBridge22 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0) = N3.frac (-167554743107244219772516245013980912276783948081616012353874752648053602425356700021503389388078089341351651254998396) (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-167554743107244219772516245013980912276783948081616012353874752648053602425356700021503389388078089341351651254998396 : Int) * (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 : Int) = (-335109486214488439545032490027961824553567896163232024707749505296107204850713400043006778776156178682703302509996792 : Int) * 1 * 2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) = N3.frac (-335109486214488439545032490027961824553567896163232024707749505296107204850713400043006778776156178682703302509996792) (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36995876125188490239342385604030648699860174768707975786203387564865577140454653277442070360076421410596498241633111738415524854736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2352915763 : Int) * (28792312726980580337982058304002628600470092181091465288492075465512433666729144013959267282276254639574061090481 : Int) * (36995876125188490239342385604030648699860174768707975786203387564865577140454653277442070360076421410596498241633111738415524854736328125 : Int) = (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003 : Int) * 32006822605 * 1155874689023618258009287504657966616672857170312922280971394397643476336580728622357485345899002004688259440604135898681640625 := rfl
  have hBridge32 : ((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) = N3.frac (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003) (36995876125188490239342385604030648699860174768707975786203387564865577140454653277442070360076421410596498241633111738415524854736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (32006822605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2352915763 : Int) * (-2352915763 : Int) * (1024436693267938986025 : Int) = (5536212587773872169 : Int) * 32006822605 * 32006822605 := rfl
  have hBridge37 : (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) = N3.frac (5536212587773872169) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082P01LogY ^ 2) = (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogY) := pow_two q11EdgeS004G021082P01LogY
  have hBridge39 : (q11EdgeS004G021082P01LogY ^ 2) = N3.frac (5536212587773872169) (1024436693267938986025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1024436693267938986025 - (5536212587773872169 : Int) * 1) * (1024436693267938986025 : Int) = (1018900480680165113856 : Int) * 1 * 1024436693267938986025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2)) = N3.frac (1018900480680165113856) (1024436693267938986025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (36995876125188490239342385604030648699860174768707975786203387564865577140454653277442070360076421410596498241633111738415524854736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1024436693267938986025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (36795944751736190462303616372543451382779773680381519627420179667448017868095456726009920399303447869535128308674168232293171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1018900480680165113856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003 : Int) * 1024436693267938986025 * (36795944751736190462303616372543451382779773680381519627420179667448017868095456726009920399303447869535128308674168232293171200000000000 : Int) = (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003 : Int) * 36995876125188490239342385604030648699860174768707975786203387564865577140454653277442070360076421410596498241633111738415524854736328125 * (1018900480680165113856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))) = N3.frac (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003) (36795944751736190462303616372543451382779773680381519627420179667448017868095456726009920399303447869535128308674168232293171200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36795944751736190462303616372543451382779773680381519627420179667448017868095456726009920399303447869535128308674168232293171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003 : Int) * (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 : Int) = (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003 : Int) * 1 * 36795944751736190462303616372543451382779773680381519627420179667448017868095456726009920399303447869535128308674168232293171200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2)))) = N3.frac (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003) (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G021082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((948925018945 : Int) * 17179869184 - (14826953421 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS004G021082P01LogUp - q11EdgeS004G021082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (948925018944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14826953421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (948925018944 : Int) = (1 : Int) * 1099511627776 * (14826953421 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082P01LogUp - q11EdgeS004G021082P01LogDown) / q11EdgeS004G021082P01LogDown) = N3.frac (1) (948925018944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3679594475173619046230361637254345138277977368038151962742017966744801786809545672600992039930344786953512830867416823229317120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-335109486214488439545032490027961824553567896163232024707749505296107204850713400043006778776156178682703302509996792 : Int) * 18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 - (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003 : Int) * 2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875) * (3679594475173619046230361637254345138277977368038151962742017966744801786809545672600992039930344786953512830867416823229317120000000000 : Int) = (-541973359657831701323623513378587620215588703033477040254501426048126984369538778949036408034440902652367956160329407990515077842631591 : Int) * 2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 * 18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) = N3.frac (-541973359657831701323623513378587620215588703033477040254501426048126984369538778949036408034440902652367956160329407990515077842631591) (3679594475173619046230361637254345138277977368038151962742017966744801786809545672600992039930344786953512830867416823229317120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3679594475173619046230361637254345138277977368038151962742017966744801786809545672600992039930344786953512830867416823229317120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (179667698983086867491716876819059821204979363673737888805762596032461024746559847294970314449723866550464493694698087071744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-541973359657831701323623513378587620215588703033477040254501426048126984369538778949036408034440902652367956160329407990515077842631591 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3679594475173619046230361637254345138277977368038151962742017966744801786809545672600992039930344786953512830867416823229317120000000000) * (179667698983086867491716876819059821204979363673737888805762596032461024746559847294970314449723866550464493694698087071744000000000000000000000 : Int) = (222608775023596666851291883221765892545750656252294954410340858903601050013390590172018380327802861441239761971443350369710685324126657461329621 : Int) * 3679594475173619046230361637254345138277977368038151962742017966744801786809545672600992039930344786953512830867416823229317120000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) + ((q11EdgeS004G021082P01LogK : Rat) * L2.lo)) = N3.frac (222608775023596666851291883221765892545750656252294954410340858903601050013390590172018380327802861441239761971443350369710685324126657461329621) (179667698983086867491716876819059821204979363673737888805762596032461024746559847294970314449723866550464493694698087071744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-335109486214488439545032490027961824553567896163232024707749505296107204850713400043006778776156178682703302509996792 : Int) * 18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 + (67745886468538122872125852594672830827480709102953159222060346863389768046938891601941852028397970062055691945717714152003 : Int) * 2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875) * (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 : Int) = (-2709866798289023014845180490647193849372754169505730239854301223922190801153967115209088162389000629557782984861522928568683953784853949 : Int) * 2275143218905841473937994252005568512457158404952958738129571579557264497313756496465000381178484251962827559716796875 * 18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) = N3.frac (-2709866798289023014845180490647193849372754169505730239854301223922190801153967115209088162389000629557782984861522928568683953784853949) (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (948925018944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (876093922660385487197705151727225032923327944770988562557623325415428996859415636333569533316748758798455435920813529340313600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2709866798289023014845180490647193849372754169505730239854301223922190801153967115209088162389000629557782984861522928568683953784853949 : Int) * 948925018944 + (1 : Int) * 18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000) * (876093922660385487197705151727225032923327944770988562557623325415428996859415636333569533316748758798455435920813529340313600000000000 : Int) = (-129041276108077847105352816444847087910021561060090436218462144242071071961159288821825016046941761248236347370481499227319121608802569 : Int) * 18397972375868095231151808186271725691389886840190759813710089833724008934047728363004960199651723934767564154337084116146585600000000000 * 948925018944 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) + ((q11EdgeS004G021082P01LogUp - q11EdgeS004G021082P01LogDown) / q11EdgeS004G021082P01LogDown)) = N3.frac (-129041276108077847105352816444847087910021561060090436218462144242071071961159288821825016046941761248236347370481499227319121608802569) (876093922660385487197705151727225032923327944770988562557623325415428996859415636333569533316748758798455435920813529340313600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (876093922660385487197705151727225032923327944770988562557623325415428996859415636333569533316748758798455435920813529340313600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8555604713480327023415089372336181962141874460654185181226790287260048797455230823570014973796374597641166366414194622464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-129041276108077847105352816444847087910021561060090436218462144242071071961159288821825016046941761248236347370481499227319121608802569 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 876093922660385487197705151727225032923327944770988562557623325415428996859415636333569533316748758798455435920813529340313600000000000) * (8555604713480327023415089372336181962141874460654185181226790287260048797455230823570014973796374597641166366414194622464000000000000000000000 : Int) = (10600417858275587054973397139235357534465523414022057674705397054764821173577922917954327969969092259746018430197469346124806148124789759241279 : Int) * 876093922660385487197705151727225032923327944770988562557623325415428996859415636333569533316748758798455435920813529340313600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) + ((q11EdgeS004G021082P01LogUp - q11EdgeS004G021082P01LogDown) / q11EdgeS004G021082P01LogDown)) + ((q11EdgeS004G021082P01LogK : Rat) * L2.hi)) = N3.frac (10600417858275587054973397139235357534465523414022057674705397054764821173577922917954327969969092259746018430197469346124806148124789759241279) (8555604713480327023415089372336181962141874460654185181226790287260048797455230823570014973796374597641166366414194622464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (179667698983086867491716876819059821204979363673737888805762596032461024746559847294970314449723866550464493694698087071744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1362297942082 : Int) * 179667698983086867491716876819059821204979363673737888805762596032461024746559847294970314449723866550464493694698087071744000000000000000000000 ≤ (222608775023596666851291883221765892545750656252294954410340858903601050013390590172018380327802861441239761971443350369710685324126657461329621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148660271946192578066835004581555983770063870623858822428781086214518817927003397474328998030340099219192181032786336180007310900507358995152896 rfl
  have hInt115 : (222608775023596666851291883221765892545750656252294954410340858903601050013390590172018380327802861441239761971443350369710685324126657461329621 : Int) * 1099511627776 < ((1362297942082 : Int)+1) * 179667698983086867491716876819059821204979363673737888805762596032461024746559847294970314449723866550464493694698087071744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31007427036894289424881872237503837434915493049879066376981509817942206819556449820641316419383767331272312661911750891736689099492641004847103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) + ((q11EdgeS004G021082P01LogK : Rat) * L2.lo))) = N3.frac (1362297942082) 1099511627776 := root129_rdn_cert (1362297942082 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8555604713480327023415089372336181962141874460654185181226790287260048797455230823570014973796374597641166366414194622464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1362297942084 : Int)-1) * 8555604713480327023415089372336181962141874460654185181226790287260048797455230823570014973796374597641166366414194622464000000000000000000000 < (10600417858275587054973397139235357534465523414022057674705397054764821173577922917954327969969092259746018430197469346124806148124789759241279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8506042511564678314064841626233078473901390777833803295087855986792831223838192216585990669728837471423691690995642824628158161153812022165503 rfl
  have hInt119 : (10600417858275587054973397139235357534465523414022057674705397054764821173577922917954327969969092259746018430197469346124806148124789759241279 : Int) * 1099511627776 ≤ (1362297942084 : Int) * 8555604713480327023415089372336181962141874460654185181226790287260048797455230823570014973796374597641166366414194622464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49562201915648709350247746103103488240483682820381886138934300467217573617038606984024304067537126217474675418551797835841838846187977834496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) + ((q11EdgeS004G021082P01LogUp - q11EdgeS004G021082P01LogDown) / q11EdgeS004G021082P01LogDown)) + ((q11EdgeS004G021082P01LogK : Rat) * L2.hi))) = N3.frac (1362297942084) 1099511627776 := root129_rup_cert (1362297942084 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082P01LogPositive.lo = N3.frac (681148971041) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G021082P01LogPositive.hi = N3.frac (340574485521) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1362297942082 : Int) * 549755813888 = (681148971041 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) + ((q11EdgeS004G021082P01LogK : Rat) * L2.lo))) = q11EdgeS004G021082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1362297942084 : Int) * 274877906944 = (340574485521 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082P01LogY * q11EdgeS004G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P01LogY) * q11EdgeS004G021082P01LogP6) / ((1 : Rat) - (q11EdgeS004G021082P01LogY ^ 2))))) + ((q11EdgeS004G021082P01LogUp - q11EdgeS004G021082P01LogDown) / q11EdgeS004G021082P01LogDown)) + ((q11EdgeS004G021082P01LogK : Rat) * L2.hi))) = q11EdgeS004G021082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082P01LogValue : QI := ⟨((681148971041 : Rat) / 549755813888), ((340574485521 : Rat) / 274877906944)⟩
theorem q11EdgeS004G021082P01LogValue_exact : logI q11EdgeS004G021082P01LogArgument = q11EdgeS004G021082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P01LogArgument q11EdgeS004G021082P01LogK q11EdgeS004G021082P01LogPositive q11EdgeS004G021082P01LogValue q11EdgeS004G021082P01LogK_exact q11EdgeS004G021082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P01LogArgument = N3.frac (1805473899908792750643635447477512900442849) (522996945744718403527372546568097006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (522996945744718403527372546568097006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522996945744718403527372546568097006249999 rfl
  have hInt7 : (0 : Int) * 522996945744718403527372546568097006250000 < (1805473899908792750643635447477512900442849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1805473899908792750643635447477512900442848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P01LogPositive.lo = N3.frac (681148971041) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G021082P01LogPositive.hi = N3.frac (340574485521) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G021082P01LogValue.lo = N3.frac (681148971041) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G021082P01LogValue.hi = N3.frac (340574485521) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (681148971041 : Int) * 549755813888 = (681148971041 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G021082P01LogPositive.lo = q11EdgeS004G021082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (340574485521 : Int) * 274877906944 = (340574485521 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G021082P01LogPositive.hi = q11EdgeS004G021082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P01AtanMagnitude : Rat := ((1218058092201818600207 : Rat) / 567281573762500000000)
def q11EdgeS004G021082P01AtanReduced : Rat := ((567281573762500000000 : Rat) / 1218058092201818600207)
def q11EdgeS004G021082P01AtanRatio : Rat := ((-83494944676818600207 : Rat) / 3003397758166137200414)
def q11EdgeS004G021082P01AtanDown : Rat := ((-15283300769 : Rat) / 549755813888)
def q11EdgeS004G021082P01AtanUp : Rat := ((-30566601537 : Rat) / 1099511627776)
def q11EdgeS004G021082P01AtanIndex : Nat := 2
theorem q11EdgeS004G021082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P01AtanArgument = q11EdgeS004G021082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P01AtanArgument = N3.frac (1218058092201818600207) (567281573762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt5 : (0 : Int) * 567281573762500000000 ≤ (1218058092201818600207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218058092201818600207 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P01AtanMagnitude = N3.frac (1218058092201818600207) (567281573762500000000) := rfl
  have hInt8 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1218058092201818600207 : Int) * 567281573762500000000 = (1218058092201818600207 : Int) * 567281573762500000000 := rfl
  have hBridge11 : q11EdgeS004G021082P01AtanArgument = q11EdgeS004G021082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P01AtanMagnitude = q11EdgeS004G021082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P01AtanMagnitude = N3.frac (1218058092201818600207) (567281573762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt5 : (1 : Int) * 567281573762500000000 < (1218058092201818600207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650776518439318600206 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 567281573762500000000 * (1218058092201818600207 : Int) = (567281573762500000000 : Int) * 1 * (1218058092201818600207 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P01AtanMagnitude) = N3.frac (567281573762500000000) (1218058092201818600207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P01AtanReduced = N3.frac (567281573762500000000) (1218058092201818600207) := rfl
  have hInt14 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (567281573762500000000 : Int) * 1218058092201818600207 = (567281573762500000000 : Int) * 1218058092201818600207 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P01AtanMagnitude) = q11EdgeS004G021082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P01AtanIndex_exact : atIdx q11EdgeS004G021082P01AtanReduced = q11EdgeS004G021082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P01AtanReduced = N3.frac (567281573762500000000) (1218058092201818600207) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1218058092201818600207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218058092201818600206 rfl
  have hInt12 : (1 : Int) * 1218058092201818600207 ≤ (567281573762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3320194497898181399793 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1218058092201818600207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218058092201818600206 rfl
  have hInt24 : (3 : Int) * 1218058092201818600207 ≤ (567281573762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 884078313494544199379 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1218058092201818600207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218058092201818600206 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (567281573762500000000 : Int) * 8 < (5 : Int) * 1218058092201818600207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1552037870909093001034 rfl
  have hBridge37 : q11EdgeS004G021082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G021082P01AtanIndex]
theorem q11EdgeS004G021082P01AtanRatio_exact : (q11EdgeS004G021082P01AtanReduced - (q11EdgeS004G021082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P01AtanReduced * ((q11EdgeS004G021082P01AtanIndex : Rat) / 4)) = q11EdgeS004G021082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P01AtanReduced = N3.frac (567281573762500000000) (1218058092201818600207) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G021082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2436116184403637200414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((567281573762500000000 : Int) * 2 - (1 : Int) * 1218058092201818600207) * (2436116184403637200414 : Int) = (-83494944676818600207 : Int) * 1218058092201818600207 * 2 := rfl
  have hBridge16 : (q11EdgeS004G021082P01AtanReduced - ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-83494944676818600207) (2436116184403637200414) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (567281573762500000000 : Int) * (1 : Int) * (1218058092201818600207 : Int) = (283640786881250000000 : Int) * 1218058092201818600207 * 2 := rfl
  have hBridge22 : (q11EdgeS004G021082P01AtanReduced * ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (283640786881250000000) (1218058092201818600207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1218058092201818600207 + (283640786881250000000 : Int) * 1) * (1218058092201818600207 : Int) = (1501698879083068600207 : Int) * 1 * 1218058092201818600207 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P01AtanReduced * ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1501698879083068600207) (1218058092201818600207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2436116184403637200414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1218058092201818600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3003397758166137200414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1501698879083068600207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-83494944676818600207 : Int) * 1218058092201818600207 * (3003397758166137200414 : Int) = (-83494944676818600207 : Int) * 2436116184403637200414 * (1501698879083068600207 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P01AtanReduced - ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P01AtanReduced * ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-83494944676818600207) (3003397758166137200414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P01AtanRatio = N3.frac (-83494944676818600207) (3003397758166137200414) := rfl
  have hInt35 : (3003397758166137200414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3003397758166137200414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-83494944676818600207 : Int) * 3003397758166137200414 = (-83494944676818600207 : Int) * 3003397758166137200414 := rfl
  have hBridge38 : ((q11EdgeS004G021082P01AtanReduced - ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P01AtanReduced * ((q11EdgeS004G021082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P01AtanDown_exact : rdn q11EdgeS004G021082P01AtanRatio = q11EdgeS004G021082P01AtanDown := by
  have hBridge1 : q11EdgeS004G021082P01AtanRatio = N3.frac (-83494944676818600207) (3003397758166137200414) := rfl
  have hInt2 : 0 < (3003397758166137200414 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-30566601538 : Int) * 3003397758166137200414 ≤ (-83494944676818600207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1310916043021246087100 rfl
  have hInt4 : (-83494944676818600207 : Int) * 1099511627776 < ((-30566601538 : Int)+1) * 3003397758166137200414 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692481715144891113313 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P01AtanRatio) = N3.frac (-30566601538) 1099511627776 := root129_rdn_cert (-30566601538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30566601538 : Int) * 549755813888 = (-15283300769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P01AtanRatio) = q11EdgeS004G021082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P01AtanUp_exact : rup q11EdgeS004G021082P01AtanRatio = q11EdgeS004G021082P01AtanUp := by
  have hBridge1 : q11EdgeS004G021082P01AtanRatio = N3.frac (-83494944676818600207) (3003397758166137200414) := rfl
  have hInt2 : 0 < (3003397758166137200414 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-30566601537 : Int)-1) * 3003397758166137200414 < (-83494944676818600207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1310916043021246087099 rfl
  have hInt4 : (-83494944676818600207 : Int) * 1099511627776 ≤ (-30566601537 : Int) * 3003397758166137200414 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1692481715144891113314 rfl
  have hBridge5 : (rup q11EdgeS004G021082P01AtanRatio) = N3.frac (-30566601537) 1099511627776 := root129_rup_cert (-30566601537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P01AtanUp = N3.frac (-30566601537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30566601537 : Int) * 1099511627776 = (-30566601537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P01AtanRatio) = q11EdgeS004G021082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P01AtanH0 : Rat := ((794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967 : Rat) / (315 * 2 ^ 390))
def q11EdgeS004G021082P01AtanH1 : Rat := ((875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913 : Rat) / (315 * 2 ^ 312))
def q11EdgeS004G021082P01AtanH2 : Rat := ((1738280534743298966835867548114100655971889643373111734850004243773955247 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G021082P01AtanH3 : Rat := ((821600818430039258234100964689562080678315504029 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G021082P01AtanH4 : Rat := ((302040344581697162410885 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G021082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P01AtanP1 : Rat := ((233579282395715991361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G021082P01AtanP2 : Rat := ((54559281164497638432632311422819026632321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G021082P01AtanP3 : Rat := ((12743917742429462309742578182054895984198132734623965759378881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G021082P01AtanP4 : Rat := ((2976715161186706785224244747107217062597585494404864347795092329965375078521847041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G021082P01AtanP5 : Rat := ((695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G021082P01AtanP6 : Rat := ((162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G021082P01AtanH6_exact : hsum (-q11EdgeS004G021082P01AtanDown ^ 2) 6 0 = q11EdgeS004G021082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge8 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (-233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P01AtanH5_exact : hsum (-q11EdgeS004G021082P01AtanDown ^ 2) 5 1 = q11EdgeS004G021082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge8 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (-233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-233579282395715991361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH6)) = q11EdgeS004G021082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P01AtanDown ^ 2) 5 0 q11EdgeS004G021082P01AtanH6 q11EdgeS004G021082P01AtanH5 q11EdgeS004G021082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b2d1653a7f83cfa : q11EdgeS004G021082P01AtanH4 = N3.frac (302040344581697162410885) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanH4_exact : hsum (-q11EdgeS004G021082P01AtanDown ^ 2) 4 2 = q11EdgeS004G021082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge8 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (-233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P01AtanH4 = N3.frac (302040344581697162410885) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b2d1653a7f83cfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-233579282395715991361 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-21234480217792362851 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH5) = N3.frac (-21234480217792362851) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-21234480217792362851 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302040344581697162410885 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH5)) = N3.frac (302040344581697162410885) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302040344581697162410885 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302040344581697162410885 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH5)) = q11EdgeS004G021082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P01AtanDown ^ 2) 4 1 q11EdgeS004G021082P01AtanH5 q11EdgeS004G021082P01AtanH4 q11EdgeS004G021082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed234b3a322f5a86 : q11EdgeS004G021082P01AtanH3 = N3.frac (821600818430039258234100964689562080678315504029) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanH3_exact : hsum (-q11EdgeS004G021082P01AtanDown ^ 2) 3 3 = q11EdgeS004G021082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge8 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (-233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P01AtanH3 = N3.frac (821600818430039258234100964689562080678315504029) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ed234b3a322f5a86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P01AtanH4 = N3.frac (302040344581697162410885) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b2d1653a7f83cfa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-233579282395715991361 : Int) * (302040344581697162410885 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-70550366941947607924536244763873982592364485 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH4) = N3.frac (-70550366941947607924536244763873982592364485) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-70550366941947607924536244763873982592364485 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821600818430039258234100964689562080678315504029 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH4)) = N3.frac (821600818430039258234100964689562080678315504029) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821600818430039258234100964689562080678315504029 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821600818430039258234100964689562080678315504029 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH4)) = q11EdgeS004G021082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P01AtanDown ^ 2) 3 2 q11EdgeS004G021082P01AtanH4 q11EdgeS004G021082P01AtanH3 q11EdgeS004G021082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_64484acd5c682540 : q11EdgeS004G021082P01AtanH2 = N3.frac (1738280534743298966835867548114100655971889643373111734850004243773955247) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanH2_exact : hsum (-q11EdgeS004G021082P01AtanDown ^ 2) 2 4 = q11EdgeS004G021082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge8 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (-233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P01AtanH2 = N3.frac (1738280534743298966835867548114100655971889643373111734850004243773955247) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64484acd5c682540
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P01AtanH3 = N3.frac (821600818430039258234100964689562080678315504029) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ed234b3a322f5a86
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-233579282395715991361 : Int) * (821600818430039258234100964689562080678315504029 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-191908929584621519538185835941951609157963522765135410190372124693469 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH3) = N3.frac (-191908929584621519538185835941951609157963522765135410190372124693469) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-191908929584621519538185835941951609157963522765135410190372124693469 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738280534743298966835867548114100655971889643373111734850004243773955247 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH3)) = N3.frac (1738280534743298966835867548114100655971889643373111734850004243773955247) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738280534743298966835867548114100655971889643373111734850004243773955247 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738280534743298966835867548114100655971889643373111734850004243773955247 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH3)) = q11EdgeS004G021082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P01AtanDown ^ 2) 2 3 q11EdgeS004G021082P01AtanH3 q11EdgeS004G021082P01AtanH2 q11EdgeS004G021082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48571eda1e3f3efc : q11EdgeS004G021082P01AtanH1 = N3.frac (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanH1_exact : hsum (-q11EdgeS004G021082P01AtanDown ^ 2) 1 5 = q11EdgeS004G021082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge8 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (-233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P01AtanH1 = N3.frac (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48571eda1e3f3efc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P01AtanH2 = N3.frac (1738280534743298966835867548114100655971889643373111734850004243773955247) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64484acd5c682540
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-233579282395715991361 : Int) * (1738280534743298966835867548114100655971889643373111734850004243773955247 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-406026319907781232054337508048654473472102702103184212307918023125265438854460466558652621167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH2) = N3.frac (-406026319907781232054337508048654473472102702103184212307918023125265438854460466558652621167) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-406026319907781232054337508048654473472102702103184212307918023125265438854460466558652621167 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH2)) = N3.frac (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH2)) = q11EdgeS004G021082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P01AtanDown ^ 2) 1 4 q11EdgeS004G021082P01AtanH2 q11EdgeS004G021082P01AtanH1 q11EdgeS004G021082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b74a20f50eccfa9f : q11EdgeS004G021082P01AtanH0 = N3.frac (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanH0_exact : hsum (-q11EdgeS004G021082P01AtanDown ^ 2) 0 6 = q11EdgeS004G021082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge8 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (-233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P01AtanH0 = N3.frac (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b74a20f50eccfa9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P01AtanH1 = N3.frac (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48571eda1e3f3efc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-233579282395715991361 : Int) * (875682406382027994750278784163056705031543424045742678461283366435207043963361390128796890848913 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-204541268089267848276520168940901228792763431044041472813924902949292770255551775788058128345049410156958116664240593 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH1) = N3.frac (-204541268089267848276520168940901228792763431044041472813924902949292770255551775788058128345049410156958116664240593) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-204541268089267848276520168940901228792763431044041472813924902949292770255551775788058128345049410156958116664240593 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH1)) = N3.frac (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P01AtanDown ^ 2)) * q11EdgeS004G021082P01AtanH1)) = q11EdgeS004G021082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P01AtanDown ^ 2) 0 5 q11EdgeS004G021082P01AtanH1 q11EdgeS004G021082P01AtanH0 q11EdgeS004G021082P01AtanH1_exact hBridge33
theorem q11EdgeS004G021082P01AtanP0_exact : (q11EdgeS004G021082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_90fa25f601e82bcc : q11EdgeS004G021082P01AtanP1 = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanP1_exact : (q11EdgeS004G021082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P01AtanP1 = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90fa25f601e82bcc
  have hBridge2 : q11EdgeS004G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge10 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (233579282395715991361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01AtanP0 * (q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233579282395715991361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (233579282395715991361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P01AtanP0 * (q11EdgeS004G021082P01AtanDown ^ 2)) = q11EdgeS004G021082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01AtanDown ^ 2) 0 q11EdgeS004G021082P01AtanP0 q11EdgeS004G021082P01AtanP1 q11EdgeS004G021082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_50857f2732c5b1c9 : q11EdgeS004G021082P01AtanP2 = N3.frac (54559281164497638432632311422819026632321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanP2_exact : (q11EdgeS004G021082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P01AtanP2 = N3.frac (54559281164497638432632311422819026632321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_50857f2732c5b1c9
  have hBridge2 : q11EdgeS004G021082P01AtanP1 = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90fa25f601e82bcc
  have hBridge3 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge10 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233579282395715991361 : Int) * (233579282395715991361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (54559281164497638432632311422819026632321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01AtanP1 * (q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (54559281164497638432632311422819026632321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54559281164497638432632311422819026632321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (54559281164497638432632311422819026632321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P01AtanP1 * (q11EdgeS004G021082P01AtanDown ^ 2)) = q11EdgeS004G021082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01AtanDown ^ 2) 1 q11EdgeS004G021082P01AtanP1 q11EdgeS004G021082P01AtanP2 q11EdgeS004G021082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae3c0ce965e83448 : q11EdgeS004G021082P01AtanP3 = N3.frac (12743917742429462309742578182054895984198132734623965759378881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanP3_exact : (q11EdgeS004G021082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P01AtanP3 = N3.frac (12743917742429462309742578182054895984198132734623965759378881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae3c0ce965e83448
  have hBridge2 : q11EdgeS004G021082P01AtanP2 = N3.frac (54559281164497638432632311422819026632321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_50857f2732c5b1c9
  have hBridge3 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge10 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54559281164497638432632311422819026632321 : Int) * (233579282395715991361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12743917742429462309742578182054895984198132734623965759378881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01AtanP2 * (q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (12743917742429462309742578182054895984198132734623965759378881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12743917742429462309742578182054895984198132734623965759378881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12743917742429462309742578182054895984198132734623965759378881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P01AtanP2 * (q11EdgeS004G021082P01AtanDown ^ 2)) = q11EdgeS004G021082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01AtanDown ^ 2) 2 q11EdgeS004G021082P01AtanP2 q11EdgeS004G021082P01AtanP3 q11EdgeS004G021082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03e45eff942b41fa : q11EdgeS004G021082P01AtanP4 = N3.frac (2976715161186706785224244747107217062597585494404864347795092329965375078521847041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanP4_exact : (q11EdgeS004G021082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P01AtanP4 = N3.frac (2976715161186706785224244747107217062597585494404864347795092329965375078521847041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03e45eff942b41fa
  have hBridge2 : q11EdgeS004G021082P01AtanP3 = N3.frac (12743917742429462309742578182054895984198132734623965759378881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae3c0ce965e83448
  have hBridge3 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge10 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12743917742429462309742578182054895984198132734623965759378881 : Int) * (233579282395715991361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2976715161186706785224244747107217062597585494404864347795092329965375078521847041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01AtanP3 * (q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (2976715161186706785224244747107217062597585494404864347795092329965375078521847041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2976715161186706785224244747107217062597585494404864347795092329965375078521847041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2976715161186706785224244747107217062597585494404864347795092329965375078521847041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P01AtanP3 * (q11EdgeS004G021082P01AtanDown ^ 2)) = q11EdgeS004G021082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01AtanDown ^ 2) 3 q11EdgeS004G021082P01AtanP3 q11EdgeS004G021082P01AtanP4 q11EdgeS004G021082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_97970aa639ed46ea : q11EdgeS004G021082P01AtanP5 = N3.frac (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanP5_exact : (q11EdgeS004G021082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P01AtanP5 = N3.frac (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_97970aa639ed46ea
  have hBridge2 : q11EdgeS004G021082P01AtanP4 = N3.frac (2976715161186706785224244747107217062597585494404864347795092329965375078521847041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03e45eff942b41fa
  have hBridge3 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge10 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2976715161186706785224244747107217062597585494404864347795092329965375078521847041 : Int) * (233579282395715991361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01AtanP4 * (q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P01AtanP4 * (q11EdgeS004G021082P01AtanDown ^ 2)) = q11EdgeS004G021082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01AtanDown ^ 2) 4 q11EdgeS004G021082P01AtanP4 q11EdgeS004G021082P01AtanP5 q11EdgeS004G021082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80322aeffbfbc0a9 : q11EdgeS004G021082P01AtanP6 = N3.frac (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanP6_exact : (q11EdgeS004G021082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P01AtanP6 = N3.frac (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_80322aeffbfbc0a9
  have hBridge2 : q11EdgeS004G021082P01AtanP5 = N3.frac (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_97970aa639ed46ea
  have hBridge3 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15283300769 : Int) * (-15283300769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (233579282395715991361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P01AtanDown ^ 2) = (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanDown) := pow_two q11EdgeS004G021082P01AtanDown
  have hBridge10 : (q11EdgeS004G021082P01AtanDown ^ 2) = N3.frac (233579282395715991361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (695298991246439029845523881751412655293722211600321169388750163645479051544602379152080482326119412801 : Int) * (233579282395715991361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P01AtanP5 * (q11EdgeS004G021082P01AtanDown ^ 2)) = N3.frac (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P01AtanP5 * (q11EdgeS004G021082P01AtanDown ^ 2)) = q11EdgeS004G021082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P01AtanDown ^ 2) 5 q11EdgeS004G021082P01AtanP5 q11EdgeS004G021082P01AtanP6 q11EdgeS004G021082P01AtanP5_exact hBridge19
def q11EdgeS004G021082P01AtanSeries : QI := ⟨((-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691 : Rat) / (4095 * 2 ^ 507)), ((-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS004G021082P01AtanShifted : QI := ⟨((71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349 : Rat) / (390529632568359375 * 2 ^ 507)), ((14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS004G021082P01AtanPositive : QI := ⟨((37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873 : Rat) / (78105926513671875 * 2 ^ 507)), ((185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G021082P01AtanValue : QI := ⟨((623940809811 : Rat) / 549755813888), ((155985202453 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f2735c4da38baadb : q11EdgeS004G021082P01AtanSeries.lo = N3.frac (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e97115f609ae73d : q11EdgeS004G021082P01AtanSeries.hi = N3.frac (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanSeries_exact : atser q11EdgeS004G021082P01AtanRatio = q11EdgeS004G021082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P01AtanRatio q11EdgeS004G021082P01AtanDown q11EdgeS004G021082P01AtanUp q11EdgeS004G021082P01AtanH0 q11EdgeS004G021082P01AtanP6 q11EdgeS004G021082P01AtanSeries
    q11EdgeS004G021082P01AtanDown_exact q11EdgeS004G021082P01AtanUp_exact q11EdgeS004G021082P01AtanH0_exact q11EdgeS004G021082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P01AtanDown = N3.frac (-15283300769) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G021082P01AtanUp = N3.frac (-30566601537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P01AtanH0 = N3.frac (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b74a20f50eccfa9f
  have hBridge7 : q11EdgeS004G021082P01AtanP6 = N3.frac (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_80322aeffbfbc0a9
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-15283300769 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15283300768 rfl
  have hBridge11 : q11EdgeS004G021082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-15283300769 : Int) * (794139903651223433071268928249954353081614780261539363353023670126644458143128214150323549570134849908504662167921169967 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-12137079000166329002448944442928333188667140690932950573057037076121747574528459747389236586744051571040348882951074824088030804623 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanH0) = N3.frac (-12137079000166329002448944442928333188667140690932950573057037076121747574528459747389236586744051571040348882951074824088030804623) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082P01AtanDown) = N3.frac (15283300769) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15283300769) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15283300769 : Int) * (162407439425808443261481920969712420064882329144811739318391147952357576813550939325565076642673388937658571622614908812161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2482121743867779099344899510836003055286467130913412367884994967343059329077519640615081077212514143366753340739352013639765087851809 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082P01AtanDown) * q11EdgeS004G021082P01AtanP6) = N3.frac (2482121743867779099344899510836003055286467130913412367884994967343059329077519640615081077212514143366753340739352013639765087851809) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2482121743867779099344899510836003055286467130913412367884994967343059329077519640615081077212514143366753340739352013639765087851809 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2482121743867779099344899510836003055286467130913412367884994967343059329077519640615081077212514143366753340739352013639765087851809 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082P01AtanDown) * q11EdgeS004G021082P01AtanP6) / (13 : Rat)) = N3.frac (2482121743867779099344899510836003055286467130913412367884994967343059329077519640615081077212514143366753340739352013639765087851809) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-12137079000166329002448944442928333188667140690932950573057037076121747574528459747389236586744051571040348882951074824088030804623 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2482121743867779099344899510836003055286467130913412367884994967343059329077519640615081077212514143366753340739352013639765087851809 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanH0) - (((-q11EdgeS004G021082P01AtanDown) * q11EdgeS004G021082P01AtanP6) / (13 : Rat))) = N3.frac (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-12137079000166329002448944442928333188667140690932950573057037076121747574528459747389236586744051571040348882951074824088030804623 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2482121743867779099344899510836003055286467130913412367884994967343059329077519640615081077212514143366753340739352013639765087851809 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-47686691578511645642074166252906622760280377952752320011211006162043491587227928147448316731653102225838974673430111447623260742041303862772056114210898021 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanH0) + (((-q11EdgeS004G021082P01AtanDown) * q11EdgeS004G021082P01AtanP6) / (13 : Rat))) = N3.frac (-47686691578511645642074166252906622760280377952752320011211006162043491587227928147448316731653102225838974673430111447623260742041303862772056114210898021) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30566601537 : Int) * 549755813888 - (-15283300769 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G021082P01AtanUp - q11EdgeS004G021082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-47686691578511645642074166252906622760280377952752320011211006162043491587227928147448316731653102225838974673430111447623260742041303862772056114210898021 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanH0) + (((-q11EdgeS004G021082P01AtanDown) * q11EdgeS004G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P01AtanUp - q11EdgeS004G021082P01AtanDown)) = N3.frac (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082P01AtanSeries.lo = N3.frac (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2735c4da38baadb
  have hBridge53 : q11EdgeS004G021082P01AtanSeries.hi = N3.frac (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e97115f609ae73d
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanH0) - (((-q11EdgeS004G021082P01AtanDown) * q11EdgeS004G021082P01AtanP6) / (13 : Rat))) = q11EdgeS004G021082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082P01AtanDown * q11EdgeS004G021082P01AtanH0) + (((-q11EdgeS004G021082P01AtanDown) * q11EdgeS004G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P01AtanUp - q11EdgeS004G021082P01AtanDown)) = q11EdgeS004G021082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a2636e9c77ee2999 : q11EdgeS004G021082P01AtanShifted.lo = N3.frac (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f68c24295ac701e : q11EdgeS004G021082P01AtanShifted.hi = N3.frac (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanShifted_exact : atanS q11EdgeS004G021082P01AtanReduced = q11EdgeS004G021082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P01AtanReduced q11EdgeS004G021082P01AtanRatio q11EdgeS004G021082P01AtanIndex q11EdgeS004G021082P01AtanSeries q11EdgeS004G021082P01AtanShifted
    q11EdgeS004G021082P01AtanIndex_exact q11EdgeS004G021082P01AtanRatio_exact q11EdgeS004G021082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P01AtanSeries.lo = N3.frac (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2735c4da38baadb
  have hBridge9 : q11EdgeS004G021082P01AtanSeries.hi = N3.frac (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e97115f609ae73d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-47686691578511645643637902951543323592867664644579001936041480454518941378995474976874444108971939599426475752073995357944315346707095631365108119557537691 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G021082P01AtanSeries.lo) = N3.frac (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-47686691576951152439737253632361256469264384785999328141800232619225101969348790297049520318763374016360825305522458703123485336675476291921630634678517861 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G021082P01AtanSeries.hi) = N3.frac (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P01AtanShifted.lo = N3.frac (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2636e9c77ee2999
  have hBridge21 : q11EdgeS004G021082P01AtanShifted.hi = N3.frac (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f68c24295ac701e
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G021082P01AtanSeries.lo) = q11EdgeS004G021082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G021082P01AtanSeries.hi) = q11EdgeS004G021082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_afd31caa33b7a9aa : q11EdgeS004G021082P01AtanPositive.lo = N3.frac (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c5aa6134921c7a : q11EdgeS004G021082P01AtanPositive.hi = N3.frac (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P01AtanPositive_exact : atanP q11EdgeS004G021082P01AtanMagnitude = q11EdgeS004G021082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P01AtanMagnitude q11EdgeS004G021082P01AtanReduced q11EdgeS004G021082P01AtanShifted q11EdgeS004G021082P01AtanPositive
    q11EdgeS004G021082P01AtanReduced_exact q11EdgeS004G021082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P01AtanMagnitude = N3.frac (1218058092201818600207) (567281573762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt7 : (1 : Int) * 567281573762500000000 < (1218058092201818600207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650776518439318600206 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P01AtanShifted.lo = N3.frac (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2636e9c77ee2999
  have hBridge24 : q11EdgeS004G021082P01AtanShifted.hi = N3.frac (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f68c24295ac701e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) - (14263740505337708212843538008970535186813584167695628952485407557950552289985618011962371295567857942800373498023109968093039251805790831095237401359185722576810525274863 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P01AtanShifted.hi) = N3.frac (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (71318702526539720835105405409288166652319207023736168199367505344784750332974979681229265108121497222303291011334318668110208277768280515581351648932491807385659311915349 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P01AtanShifted.lo) = N3.frac (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P01AtanPositive.lo = N3.frac (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afd31caa33b7a9aa
  have hBridge46 : q11EdgeS004G021082P01AtanPositive.hi = N3.frac (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2c5aa6134921c7a
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P01AtanShifted.hi) = q11EdgeS004G021082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P01AtanShifted.lo) = q11EdgeS004G021082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P01AtanValue_exact : atanI q11EdgeS004G021082P01AtanArgument = q11EdgeS004G021082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P01AtanArgument q11EdgeS004G021082P01AtanMagnitude q11EdgeS004G021082P01AtanPositive q11EdgeS004G021082P01AtanValue
    q11EdgeS004G021082P01AtanMagnitude_exact q11EdgeS004G021082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P01AtanArgument = N3.frac (1218058092201818600207) (567281573762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt7 : (0 : Int) * 567281573762500000000 ≤ (1218058092201818600207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218058092201818600207 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P01AtanPositive.lo = N3.frac (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afd31caa33b7a9aa
  have hBridge10 : q11EdgeS004G021082P01AtanPositive.hi = N3.frac (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2c5aa6134921c7a
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1247881619622 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12017504314976109864759120929657924829014433674523363623686247615610877576185100462156983484017211696492111207344778768299491769352884999736321287555577595814998806888448 rfl
  have hInt13 : (37142005629384630498921751026597199314539027724021182477485700233847692459181422232641246308524576697395553406269000060338754994154196951679762092556419178309830365465873 : Int) * 1099511627776 < ((1247881619622 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20708410087696499895260439149709796187409270374662061945000466623533819436210266486688209455617987335570586476987151140838068449288229952786579885487622404185001193111551 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P01AtanPositive.lo) = N3.frac (1247881619622) 1099511627776 := root129_rdn_cert (1247881619622 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1247881619624 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60087522818325929034981442332868234015908571602904921366039451179759696332166890893647258088943069961201883412674799529388767765808593323496853105009528779796254541479935 rfl
  have hInt17 : (185710028147071972724539187628617321098444341436832081975898626215436109052077389397767440337650560152397473333617111449850330394139956646022084826111560570860617671114411 : Int) * 1099511627776 ≤ (1247881619624 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103542049195037119765116358063970371066209948643022206477394120015963788729809943850578706609232925199111605008984850016299033327396981439117652760206471220203745458520064 rfl
  have hBridge18 : (rup q11EdgeS004G021082P01AtanPositive.hi) = N3.frac (1247881619624) 1099511627776 := root129_rup_cert (1247881619624 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P01AtanValue.lo = N3.frac (623940809811) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G021082P01AtanValue.hi = N3.frac (155985202453) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1247881619622 : Int) * 549755813888 = (623940809811 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P01AtanPositive.lo) = q11EdgeS004G021082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1247881619624 : Int) * 137438953472 = (155985202453 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P01AtanPositive.hi) = q11EdgeS004G021082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P01 : EV := ⟨⟨((274217736005 : Rat) / 1099511627776), ((274217736009 : Rat) / 1099511627776)⟩, ⟨((681148971041 : Rat) / 1099511627776), ((340574485521 : Rat) / 549755813888)⟩, ⟨((623940809811 : Rat) / 549755813888), ((155985202453 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G021082P01AtU_exact : edge q11EdgeS004G021082P01U q11EdgeS004G021082Y = q11EdgeS004G021082P01 := by
  refine q11Edge082_exact q11EdgeS004G021082P01U q11EdgeS004G021082Y q11EdgeS004G021082P01LogArgument q11EdgeS004G021082P01AtanArgument q11EdgeS004G021082P01LogValue q11EdgeS004G021082P01AtanValue q11EdgeS004G021082P01
    q11EdgeS004G021082P01LogArgument_exact q11EdgeS004G021082P01AtanArgument_exact q11EdgeS004G021082P01LogValue_exact q11EdgeS004G021082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P01U = N3.frac (1218058092201818600207) (723185277605067402500) := rfl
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
  have hInt17 : 0 < (723185277605067402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723185277605067402499 rfl
  have hInt18 : (0 : Int) * 723185277605067402500 ≤ (1218058092201818600207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218058092201818600207 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P01LogValue.lo = N3.frac (681148971041) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G021082P01LogValue.hi = N3.frac (340574485521) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (681148971041 : Int) * (1099511627776 : Int) = (681148971041 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.lo) = N3.frac (681148971041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (340574485521 : Int) * (549755813888 : Int) = (340574485521 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.hi) = N3.frac (340574485521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P01AtanValue.lo = N3.frac (623940809811) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G021082P01AtanValue.hi = N3.frac (155985202453) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((681148971041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-418362656735 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.lo) - (1 : Rat)) = N3.frac (-418362656735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (159030124352637219717794234368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1218058092201818600207 : Int) * (-418362656735 : Int) * (159030124352637219717794234368000 : Int) = (-101918003902223683076227868188829 : Int) * 723185277605067402500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.lo) - (1 : Rat))) = N3.frac (-101918003902223683076227868188829) (159030124352637219717794234368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (623940809811 : Int) * (2484845693009956558090534912 : Int) = (2212188278276454876149296875 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.lo) = N3.frac (2212188278276454876149296875) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (159030124352637219717794234368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (159030124352637219717794234368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101918003902223683076227868188829 : Int) * 2484845693009956558090534912 + (2212188278276454876149296875 : Int) * 159030124352637219717794234368000) * (159030124352637219717794234368000 : Int) = (39662045907469428997327131811171 : Int) * 159030124352637219717794234368000 * 2484845693009956558090534912 := rfl
  have hBridge57 : ((q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.lo)) = N3.frac (39662045907469428997327131811171) (159030124352637219717794234368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((340574485521 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-209181328367 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.hi) - (1 : Rat)) = N3.frac (-209181328367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1218058092201818600207 : Int) * (-209181328367 : Int) * (397575310881593049294485585920000 : Int) = (-254795009754950178644468761171969 : Int) * 723185277605067402500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.hi) - (1 : Rat))) = N3.frac (-254795009754950178644468761171969) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (621211423252489139522633728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (155985202453 : Int) * (621211423252489139522633728 : Int) = (553047069570000096496328125 : Int) * 289274111042026961 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.hi) = N3.frac (553047069570000096496328125) (621211423252489139522633728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (621211423252489139522633728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-254795009754950178644468761171969 : Int) * 621211423252489139522633728 + (553047069570000096496328125 : Int) * 397575310881593049294485585920000) * (397575310881593049294485585920000 : Int) = (99155114769849883113181238828031 : Int) * 397575310881593049294485585920000 * 621211423252489139522633728 := rfl
  have hBridge77 : ((q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.hi)) = N3.frac (99155114769849883113181238828031) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (159030124352637219717794234368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (274217736005 : Int) * 159030124352637219717794234368000 ≤ (39662045907469428997327131811171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74356311697130290034615250845696 rfl
  have hInt80 : (39662045907469428997327131811171 : Int) * 1099511627776 < ((274217736005 : Int)+1) * 159030124352637219717794234368000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84673812655506929683178983522303 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.lo))) = N3.frac (274217736005) 1099511627776 := root129_rdn_cert (274217736005 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (397575310881593049294485585920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((274217736009 : Int)-1) * 397575310881593049294485585920000 < (99155114769849883113181238828031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286532051014259295540817539629055 rfl
  have hInt84 : (99155114769849883113181238828031 : Int) * 1099511627776 ≤ (274217736009 : Int) * 397575310881593049294485585920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111043259867333753753668046290944 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.hi))) = N3.frac (274217736009) 1099511627776 := root129_rup_cert (274217736009 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P01.g.lo = N3.frac (274217736005) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (274217736005 : Int) * 1099511627776 = (274217736005 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.lo))) = q11EdgeS004G021082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P01.g.hi = N3.frac (274217736009) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (274217736009 : Int) * 1099511627776 = (274217736009 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P01AtanValue.hi))) = q11EdgeS004G021082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P01.l.lo = N3.frac (681148971041) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (681148971041 : Int) * 1099511627776 = (681148971041 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.lo) = q11EdgeS004G021082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P01.l.hi = N3.frac (340574485521) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (340574485521 : Int) * 549755813888 = (340574485521 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P01LogValue.hi) = q11EdgeS004G021082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P01.a.lo = N3.frac (623940809811) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (623940809811 : Int) * 549755813888 = (623940809811 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G021082P01AtanValue.lo = q11EdgeS004G021082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P01.a.hi = N3.frac (155985202453) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (155985202453 : Int) * 137438953472 = (155985202453 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G021082P01AtanValue.hi = q11EdgeS004G021082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P01_exact : edge (q11EdgeS004G021082X - pinnedEdge 1) q11EdgeS004G021082Y = q11EdgeS004G021082P01 := by
  rw [q11EdgeS004G021082P01U_exact]
  exact q11EdgeS004G021082P01AtU_exact

end Li2Lean.P0.Q11Data
end
