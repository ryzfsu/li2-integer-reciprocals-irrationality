/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G034.Coordinates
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
def q11EdgeS004G034082P02U : Rat := ((338341376487767947789 : Rat) / 266039101064644805000)
def q11EdgeS004G034082P02LogArgument : Rat := ((183738017022258297865270406218292629988521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082P02AtanArgument : Rat := ((338341376487767947789 : Rat) / 263178893490000000000)
theorem q11EdgeS004G034082P02U_exact : q11EdgeS004G034082X - pinnedEdge 2 = q11EdgeS004G034082P02U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (16 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (338341376487767947789 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 2) = N3.frac (338341376487767947789) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P02U = N3.frac (338341376487767947789) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (338341376487767947789 : Int) * 266039101064644805000 = (338341376487767947789 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 2) = q11EdgeS004G034082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P02LogArgument_exact : q11EdgeS004G034082P02U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P02LogArgument := by
  have hBridge1 : q11EdgeS004G034082P02U = N3.frac (338341376487767947789) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338341376487767947789 : Int) * (338341376487767947789 : Int) * (70776803295284292617219560813488025000000 : Int) = (114474887043637533485170406218292629988521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082P02U * q11EdgeS004G034082P02U) = N3.frac (114474887043637533485170406218292629988521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02U ^ 2) = (q11EdgeS004G034082P02U * q11EdgeS004G034082P02U) := pow_two q11EdgeS004G034082P02U
  have hBridge8 : (q11EdgeS004G034082P02U ^ 2) = N3.frac (114474887043637533485170406218292629988521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((114474887043637533485170406218292629988521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (183738017022258297865270406218292629988521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P02U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (183738017022258297865270406218292629988521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P02LogArgument = N3.frac (183738017022258297865270406218292629988521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183738017022258297865270406218292629988521 : Int) * 70776803295284292617219560813488025000000 = (183738017022258297865270406218292629988521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082P02U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P02AtanArgument_exact : q11EdgeS004G034082P02U / q11EdgeS004G034082Y = q11EdgeS004G034082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P02U = N3.frac (338341376487767947789) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (338341376487767947789 : Int) * 53207820212928961 * (263178893490000000000 : Int) = (338341376487767947789 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P02U / q11EdgeS004G034082Y) = N3.frac (338341376487767947789) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P02AtanArgument = N3.frac (338341376487767947789) (263178893490000000000) := rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (338341376487767947789 : Int) * 263178893490000000000 = (338341376487767947789 : Int) * 263178893490000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P02U / q11EdgeS004G034082Y) = q11EdgeS004G034082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P02LogK : Int := 1
def q11EdgeS004G034082P02LogDown : Rat := ((1427177244341 : Rat) / 1099511627776)
def q11EdgeS004G034082P02LogUp : Rat := ((713588622171 : Rat) / 549755813888)
def q11EdgeS004G034082P02LogY : Rat := ((327665616565 : Rat) / 2526688872117)
theorem q11EdgeS004G034082P02LogK_exact : logRed q11EdgeS004G034082P02LogArgument = q11EdgeS004G034082P02LogK := by
  have hBridge1 : q11EdgeS004G034082P02LogArgument = N3.frac (183738017022258297865270406218292629988521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-20253159107573777389574567859313106446119 : Int) * 183738017022258297865270406218292629988521 + (52577611867218041187516636769764681655603 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P02LogArgument.num = (183738017022258297865270406218292629988521 : Int) ∧ q11EdgeS004G034082P02LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (-20253159107573777389574567859313106446119) (52577611867218041187516636769764681655603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 183738017022258297865270406218292629988521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (183738017022258297865270406218292629988521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 183738017022258297865270406218292629988521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (283107213181137170468878243253952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183738017022258297865270406218292629988521 : Int) * 1 * (283107213181137170468878243253952100000000 : Int) = (183738017022258297865270406218292629988521 : Int) * 70776803295284292617219560813488025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P02LogArgument / pow2z (2 : Int)) = N3.frac (183738017022258297865270406218292629988521) (283107213181137170468878243253952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (283107213181137170468878243253952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283107213181137170468878243253952099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (183738017022258297865270406218292629988521 : Int) * 3 ≤ (4 : Int) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581214801657773788279701754360930510034437 rfl
  have hBridge42 : (q11EdgeS004G034082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (283107213181137170468878243253952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283107213181137170468878243253952099999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (183738017022258297865270406218292629988521 : Int) * 3 < (2 : Int) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15000375295499447341945267853026310034436 rfl
  have hBridge46 : (q11EdgeS004G034082P02LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 183738017022258297865270406218292629988521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G034082P02LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G034082P02LogDown_exact : rdn (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK) = q11EdgeS004G034082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogArgument = N3.frac (183738017022258297865270406218292629988521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183738017022258297865270406218292629988521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (183738017022258297865270406218292629988521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK) = N3.frac (183738017022258297865270406218292629988521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141553606590568585234439121626976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1427177244341 : Int) * 141553606590568585234439121626976050000000 ≤ (183738017022258297865270406218292629988521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19927794116723225163466418377763854759296 rfl
  have hInt18 : (183738017022258297865270406218292629988521 : Int) * 1099511627776 < ((1427177244341 : Int)+1) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121625812473845360070972703249212195240703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK)) = N3.frac (1427177244341) 1099511627776 := root129_rdn_cert (1427177244341 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P02LogDown = N3.frac (1427177244341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427177244341 : Int) * 1099511627776 = (1427177244341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK)) = q11EdgeS004G034082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P02LogUp_exact : rup (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK) = q11EdgeS004G034082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogArgument = N3.frac (183738017022258297865270406218292629988521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183738017022258297865270406218292629988521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (183738017022258297865270406218292629988521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK) = N3.frac (183738017022258297865270406218292629988521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141553606590568585234439121626976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1427177244342 : Int)-1) * 141553606590568585234439121626976050000000 < (183738017022258297865270406218292629988521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19927794116723225163466418377763854759295 rfl
  have hInt18 : (183738017022258297865270406218292629988521 : Int) * 1099511627776 ≤ (1427177244342 : Int) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121625812473845360070972703249212195240704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK)) = N3.frac (1427177244342) 1099511627776 := root129_rup_cert (1427177244342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P02LogUp = N3.frac (713588622171) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427177244342 : Int) * 549755813888 = (713588622171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P02LogArgument / pow2z q11EdgeS004G034082P02LogK)) = q11EdgeS004G034082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P02LogY_exact : logCoordinate q11EdgeS004G034082P02LogDown = q11EdgeS004G034082P02LogY := by
  have hBridge1 : q11EdgeS004G034082P02LogDown = N3.frac (1427177244341) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1427177244341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (327665616565 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P02LogDown - (1 : Rat)) = N3.frac (327665616565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1427177244341 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2526688872117 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P02LogDown + (1 : Rat)) = N3.frac (2526688872117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (327665616565 : Int) * 1099511627776 * (2526688872117 : Int) = (327665616565 : Int) * 1099511627776 * (2526688872117 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P02LogDown - (1 : Rat)) / (q11EdgeS004G034082P02LogDown + (1 : Rat))) = N3.frac (327665616565) (2526688872117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P02LogDown = ((q11EdgeS004G034082P02LogDown - (1 : Rat)) / (q11EdgeS004G034082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P02LogDown = N3.frac (327665616565) (2526688872117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt23 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327665616565 : Int) * 2526688872117 = (327665616565 : Int) * 2526688872117 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P02LogDown = q11EdgeS004G034082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P02LogH0 : Rat := ((117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764 : Rat) / 116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939)
def q11EdgeS004G034082P02LogH1 : Rat := ((6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897 : Rat) / 18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251)
def q11EdgeS004G034082P02LogH2 : Rat := ((2897059936769791684366358463515638576867892601602936593500251405539173255584 : Rat) / 14311109196605991705023468388028417226750073184861499204282293020477641417295)
def q11EdgeS004G034082P02LogH3 : Rat := ((454276972429602686594820393269443303873655103498631 : Rat) / 3138324128514677381499396478744736966677316506019517)
def q11EdgeS004G034082P02LogH4 : Rat := ((7910222891976549755807956 : Rat) / 70225723221278653380678579)
def q11EdgeS004G034082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P02LogP1 : Rat := ((107364756278921602399225 : Rat) / 6384156656479877580061689)
def q11EdgeS004G034082P02LogP2 : Rat := ((11527190890832235647240873713151357276280600625 : Rat) / 40757456214476329629862291931749830736069045532721)
def q11EdgeS004G034082P02LogP3 : Rat := ((1237614040574808171633195542801740117258294121743964836470324034515625 : Rat) / 260201985392836212818608516145971222304546785179299985532405327645048025769)
def q11EdgeS004G034082P02LogP4 : Rat := ((132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625 : Rat) / 1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841)
def q11EdgeS004G034082P02LogP5 : Rat := ((14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625 : Rat) / 10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449)
def q11EdgeS004G034082P02LogP6 : Rat := ((1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625 : Rat) / 67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361)
theorem q11EdgeS004G034082P02LogH6_exact : hsum (q11EdgeS004G034082P02LogY ^ 2) 6 0 = q11EdgeS004G034082P02LogH6 := by
  have hBridge1 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt2 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge6 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge8 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P02LogH5_exact : hsum (q11EdgeS004G034082P02LogY ^ 2) 5 1 = q11EdgeS004G034082P02LogH5 := by
  have hBridge1 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt2 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge6 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge8 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107364756278921602399225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6384156656479877580061689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH6)) = q11EdgeS004G034082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 5 0 q11EdgeS004G034082P02LogH6 q11EdgeS004G034082P02LogH5 q11EdgeS004G034082P02LogH6_exact hBridge32
theorem q11EdgeS004G034082P02LogH4_exact : hsum (q11EdgeS004G034082P02LogY ^ 2) 4 2 = q11EdgeS004G034082P02LogH4 := by
  have hBridge1 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt2 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge6 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge8 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogH4 = N3.frac (7910222891976549755807956) (70225723221278653380678579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70225723221278653380678579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107364756278921602399225 : Int) * (1 : Int) * (70225723221278653380678579 : Int) = (107364756278921602399225 : Int) * 6384156656479877580061689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH5) = N3.frac (107364756278921602399225) (70225723221278653380678579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70225723221278653380678579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70225723221278653380678579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70225723221278653380678579 + (107364756278921602399225 : Int) * 9) * (70225723221278653380678579 : Int) = (7910222891976549755807956 : Int) * 9 * 70225723221278653380678579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH5)) = N3.frac (7910222891976549755807956) (70225723221278653380678579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70225723221278653380678579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70225723221278653380678579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7910222891976549755807956 : Int) * 70225723221278653380678579 = (7910222891976549755807956 : Int) * 70225723221278653380678579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH5)) = q11EdgeS004G034082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 4 1 q11EdgeS004G034082P02LogH5 q11EdgeS004G034082P02LogH4 q11EdgeS004G034082P02LogH5_exact hBridge32
theorem q11EdgeS004G034082P02LogH3_exact : hsum (q11EdgeS004G034082P02LogY ^ 2) 3 3 = q11EdgeS004G034082P02LogH3 := by
  have hBridge1 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt2 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge6 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge8 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogH3 = N3.frac (454276972429602686594820393269443303873655103498631) (3138324128514677381499396478744736966677316506019517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P02LogH4 = N3.frac (7910222891976549755807956) (70225723221278653380678579) := rfl
  have hInt19 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70225723221278653380678579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (448332018359239625928485211249248138096759500859931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107364756278921602399225 : Int) * (7910222891976549755807956 : Int) * (448332018359239625928485211249248138096759500859931 : Int) = (849279152909008666619311717170737968127943234100 : Int) * 6384156656479877580061689 * 70225723221278653380678579 := rfl
  have hBridge23 : ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH4) = N3.frac (849279152909008666619311717170737968127943234100) (448332018359239625928485211249248138096759500859931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (448332018359239625928485211249248138096759500859931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3138324128514677381499396478744736966677316506019517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 448332018359239625928485211249248138096759500859931 + (849279152909008666619311717170737968127943234100 : Int) * 7) * (3138324128514677381499396478744736966677316506019517 : Int) = (454276972429602686594820393269443303873655103498631 : Int) * 7 * 448332018359239625928485211249248138096759500859931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH4)) = N3.frac (454276972429602686594820393269443303873655103498631) (3138324128514677381499396478744736966677316506019517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3138324128514677381499396478744736966677316506019517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3138324128514677381499396478744736966677316506019517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454276972429602686594820393269443303873655103498631 : Int) * 3138324128514677381499396478744736966677316506019517 = (454276972429602686594820393269443303873655103498631 : Int) * 3138324128514677381499396478744736966677316506019517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH4)) = q11EdgeS004G034082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 3 2 q11EdgeS004G034082P02LogH4 q11EdgeS004G034082P02LogH3 q11EdgeS004G034082P02LogH4_exact hBridge32
theorem q11EdgeS004G034082P02LogH2_exact : hsum (q11EdgeS004G034082P02LogY ^ 2) 2 4 = q11EdgeS004G034082P02LogH2 := by
  have hBridge1 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt2 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge6 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge8 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogH2 = N3.frac (2897059936769791684366358463515638576867892601602936593500251405539173255584) (14311109196605991705023468388028417226750073184861499204282293020477641417295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P02LogH3 = N3.frac (454276972429602686594820393269443303873655103498631) (3138324128514677381499396478744736966677316506019517) := rfl
  have hInt19 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3138324128514677381499396478744736966677316506019517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2862221839321198341004693677605683445350014636972299840856458604095528283459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107364756278921602399225 : Int) * (454276972429602686594820393269443303873655103498631 : Int) * (2862221839321198341004693677605683445350014636972299840856458604095528283459 : Int) = (6967619489718668672332957181991026303575592926127350528758560288728994425 : Int) * 6384156656479877580061689 * 3138324128514677381499396478744736966677316506019517 := rfl
  have hBridge23 : ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH3) = N3.frac (6967619489718668672332957181991026303575592926127350528758560288728994425) (2862221839321198341004693677605683445350014636972299840856458604095528283459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2862221839321198341004693677605683445350014636972299840856458604095528283459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14311109196605991705023468388028417226750073184861499204282293020477641417295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2862221839321198341004693677605683445350014636972299840856458604095528283459 + (6967619489718668672332957181991026303575592926127350528758560288728994425 : Int) * 5) * (14311109196605991705023468388028417226750073184861499204282293020477641417295 : Int) = (2897059936769791684366358463515638576867892601602936593500251405539173255584 : Int) * 5 * 2862221839321198341004693677605683445350014636972299840856458604095528283459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH3)) = N3.frac (2897059936769791684366358463515638576867892601602936593500251405539173255584) (14311109196605991705023468388028417226750073184861499204282293020477641417295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14311109196605991705023468388028417226750073184861499204282293020477641417295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14311109196605991705023468388028417226750073184861499204282293020477641417295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2897059936769791684366358463515638576867892601602936593500251405539173255584 : Int) * 14311109196605991705023468388028417226750073184861499204282293020477641417295 = (2897059936769791684366358463515638576867892601602936593500251405539173255584 : Int) * 14311109196605991705023468388028417226750073184861499204282293020477641417295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH3)) = q11EdgeS004G034082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 2 3 q11EdgeS004G034082P02LogH3 q11EdgeS004G034082P02LogH2 q11EdgeS004G034082P02LogH3_exact hBridge32
theorem q11EdgeS004G034082P02LogH1_exact : hsum (q11EdgeS004G034082P02LogY ^ 2) 1 5 = q11EdgeS004G034082P02LogH1 := by
  have hBridge1 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt2 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge6 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge8 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogH1 = N3.frac (6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897) (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P02LogH2 = N3.frac (2897059936769791684366358463515638576867892601602936593500251405539173255584) (14311109196605991705023468388028417226750073184861499204282293020477641417295) := rfl
  have hInt19 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14311109196605991705023468388028417226750073184861499204282293020477641417295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107364756278921602399225 : Int) * (2897059936769791684366358463515638576867892601602936593500251405539173255584 : Int) * (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) = (62208426807343342434650169222110916146161690983065610779549788906563131200675508616684233705704480 : Int) * 6384156656479877580061689 * 14311109196605991705023468388028417226750073184861499204282293020477641417295 := rfl
  have hBridge23 : ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH2) = N3.frac (62208426807343342434650169222110916146161690983065610779549788906563131200675508616684233705704480) (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 + (62208426807343342434650169222110916146161690983065610779549788906563131200675508616684233705704480 : Int) * 3) * (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) = (6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897 : Int) * 3 * 18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH2)) = N3.frac (6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897) (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897 : Int) * 18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 = (6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897 : Int) * 18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH2)) = q11EdgeS004G034082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 1 4 q11EdgeS004G034082P02LogH2 q11EdgeS004G034082P02LogH1 q11EdgeS004G034082P02LogH2_exact hBridge32
theorem q11EdgeS004G034082P02LogH0_exact : hsum (q11EdgeS004G034082P02LogY ^ 2) 0 6 = q11EdgeS004G034082P02LogH0 := by
  have hBridge1 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt2 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge6 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge8 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P02LogH0 = N3.frac (117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764) (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P02LogH1 = N3.frac (6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897) (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251) := rfl
  have hInt19 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107364756278921602399225 : Int) * (6153165962748845675926132160807002478202582460517257610661731044083130610489730118423320231538471897 : Int) * (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) = (660633163934285815435742294527294115091236440379724941942840976298075034236589901797492228520036239501533657579165437079825 : Int) * 6384156656479877580061689 * 18272872607824507000474445974754674686169262308602575999646543765529702437867163829419907993498302251 := rfl
  have hBridge23 : ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH1) = N3.frac (660633163934285815435742294527294115091236440379724941942840976298075034236589901797492228520036239501533657579165437079825) (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 + (660633163934285815435742294527294115091236440379724941942840976298075034236589901797492228520036239501533657579165437079825 : Int) * 1) * (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) = (117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764 : Int) * 1 * 116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH1)) = N3.frac (117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764) (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764 : Int) * 116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 = (117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764 : Int) * 116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P02LogY ^ 2) * q11EdgeS004G034082P02LogH1)) = q11EdgeS004G034082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 0 5 q11EdgeS004G034082P02LogH1 q11EdgeS004G034082P02LogH0 q11EdgeS004G034082P02LogH1_exact hBridge32
theorem q11EdgeS004G034082P02LogP0_exact : (q11EdgeS004G034082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P02LogP0 := by
  have hBridge1 : q11EdgeS004G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P02LogP1_exact : (q11EdgeS004G034082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P02LogP1 := by
  have hBridge1 : q11EdgeS004G034082P02LogP1 = N3.frac (107364756278921602399225) (6384156656479877580061689) := rfl
  have hBridge2 : q11EdgeS004G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt4 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge8 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge10 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (107364756278921602399225 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 1 * 6384156656479877580061689 := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogP0 * (q11EdgeS004G034082P02LogY ^ 2)) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107364756278921602399225 : Int) * 6384156656479877580061689 = (107364756278921602399225 : Int) * 6384156656479877580061689 := rfl
  have hBridge19 : (q11EdgeS004G034082P02LogP0 * (q11EdgeS004G034082P02LogY ^ 2)) = q11EdgeS004G034082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 0 q11EdgeS004G034082P02LogP0 q11EdgeS004G034082P02LogP1 q11EdgeS004G034082P02LogP0_exact hBridge19
theorem q11EdgeS004G034082P02LogP2_exact : (q11EdgeS004G034082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P02LogP2 := by
  have hBridge1 : q11EdgeS004G034082P02LogP2 = N3.frac (11527190890832235647240873713151357276280600625) (40757456214476329629862291931749830736069045532721) := rfl
  have hBridge2 : q11EdgeS004G034082P02LogP1 = N3.frac (107364756278921602399225) (6384156656479877580061689) := rfl
  have hBridge3 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt4 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge8 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge10 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge9.trans hBridge8
  have hInt11 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40757456214476329629862291931749830736069045532721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107364756278921602399225 : Int) * (107364756278921602399225 : Int) * (40757456214476329629862291931749830736069045532721 : Int) = (11527190890832235647240873713151357276280600625 : Int) * 6384156656479877580061689 * 6384156656479877580061689 := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogP1 * (q11EdgeS004G034082P02LogY ^ 2)) = N3.frac (11527190890832235647240873713151357276280600625) (40757456214476329629862291931749830736069045532721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40757456214476329629862291931749830736069045532721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40757456214476329629862291931749830736069045532721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11527190890832235647240873713151357276280600625 : Int) * 40757456214476329629862291931749830736069045532721 = (11527190890832235647240873713151357276280600625 : Int) * 40757456214476329629862291931749830736069045532721 := rfl
  have hBridge19 : (q11EdgeS004G034082P02LogP1 * (q11EdgeS004G034082P02LogY ^ 2)) = q11EdgeS004G034082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 1 q11EdgeS004G034082P02LogP1 q11EdgeS004G034082P02LogP2 q11EdgeS004G034082P02LogP1_exact hBridge19
theorem q11EdgeS004G034082P02LogP3_exact : (q11EdgeS004G034082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P02LogP3 := by
  have hBridge1 : q11EdgeS004G034082P02LogP3 = N3.frac (1237614040574808171633195542801740117258294121743964836470324034515625) (260201985392836212818608516145971222304546785179299985532405327645048025769) := rfl
  have hBridge2 : q11EdgeS004G034082P02LogP2 = N3.frac (11527190890832235647240873713151357276280600625) (40757456214476329629862291931749830736069045532721) := rfl
  have hBridge3 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt4 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge8 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge10 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge9.trans hBridge8
  have hInt11 : (40757456214476329629862291931749830736069045532721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (260201985392836212818608516145971222304546785179299985532405327645048025769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11527190890832235647240873713151357276280600625 : Int) * (107364756278921602399225 : Int) * (260201985392836212818608516145971222304546785179299985532405327645048025769 : Int) = (1237614040574808171633195542801740117258294121743964836470324034515625 : Int) * 40757456214476329629862291931749830736069045532721 * 6384156656479877580061689 := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogP2 * (q11EdgeS004G034082P02LogY ^ 2)) = N3.frac (1237614040574808171633195542801740117258294121743964836470324034515625) (260201985392836212818608516145971222304546785179299985532405327645048025769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (260201985392836212818608516145971222304546785179299985532405327645048025769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (260201985392836212818608516145971222304546785179299985532405327645048025769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1237614040574808171633195542801740117258294121743964836470324034515625 : Int) * 260201985392836212818608516145971222304546785179299985532405327645048025769 = (1237614040574808171633195542801740117258294121743964836470324034515625 : Int) * 260201985392836212818608516145971222304546785179299985532405327645048025769 := rfl
  have hBridge19 : (q11EdgeS004G034082P02LogP2 * (q11EdgeS004G034082P02LogY ^ 2)) = q11EdgeS004G034082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 2 q11EdgeS004G034082P02LogP2 q11EdgeS004G034082P02LogP3 q11EdgeS004G034082P02LogP2_exact hBridge19
theorem q11EdgeS004G034082P02LogP4_exact : (q11EdgeS004G034082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P02LogP4 := by
  have hBridge1 : q11EdgeS004G034082P02LogP4 = N3.frac (132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625) (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841) := rfl
  have hBridge2 : q11EdgeS004G034082P02LogP3 = N3.frac (1237614040574808171633195542801740117258294121743964836470324034515625) (260201985392836212818608516145971222304546785179299985532405327645048025769) := rfl
  have hBridge3 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt4 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge8 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge10 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge9.trans hBridge8
  have hInt11 : (260201985392836212818608516145971222304546785179299985532405327645048025769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1237614040574808171633195542801740117258294121743964836470324034515625 : Int) * (107364756278921602399225 : Int) * (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 : Int) = (132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625 : Int) * 260201985392836212818608516145971222304546785179299985532405327645048025769 * 6384156656479877580061689 := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogP3 * (q11EdgeS004G034082P02LogY ^ 2)) = N3.frac (132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625) (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625 : Int) * 1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 = (132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625 : Int) * 1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 := rfl
  have hBridge19 : (q11EdgeS004G034082P02LogP3 * (q11EdgeS004G034082P02LogY ^ 2)) = q11EdgeS004G034082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 3 q11EdgeS004G034082P02LogP3 q11EdgeS004G034082P02LogP4 q11EdgeS004G034082P02LogP3_exact hBridge19
theorem q11EdgeS004G034082P02LogP5_exact : (q11EdgeS004G034082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P02LogP5 := by
  have hBridge1 : q11EdgeS004G034082P02LogP5 = N3.frac (14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625) (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449) := rfl
  have hBridge2 : q11EdgeS004G034082P02LogP4 = N3.frac (132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625) (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841) := rfl
  have hBridge3 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt4 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge8 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge10 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge9.trans hBridge8
  have hInt11 : (1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132876129833685670443109122376296033562631549825651021676668417979910823318566531710750390625 : Int) * (107364756278921602399225 : Int) * (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 : Int) = (14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625 : Int) * 1661170237074955181861313270432243153288114755327506909058776705957245676169742166310900726681663841 * 6384156656479877580061689 := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogP4 * (q11EdgeS004G034082P02LogY ^ 2)) = N3.frac (14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625) (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625 : Int) * 10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 = (14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625 : Int) * 10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 := rfl
  have hBridge19 : (q11EdgeS004G034082P02LogP4 * (q11EdgeS004G034082P02LogY ^ 2)) = q11EdgeS004G034082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 4 q11EdgeS004G034082P02LogP4 q11EdgeS004G034082P02LogP5 q11EdgeS004G034082P02LogP4_exact hBridge19
theorem q11EdgeS004G034082P02LogP6_exact : (q11EdgeS004G034082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P02LogP6 := by
  have hBridge1 : q11EdgeS004G034082P02LogP6 = N3.frac (1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625) (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361) := rfl
  have hBridge2 : q11EdgeS004G034082P02LogP5 = N3.frac (14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625) (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449) := rfl
  have hBridge3 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hInt4 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge8 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge10 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge9.trans hBridge8
  have hInt11 : (10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14266213294880005641639896502594371883880522953144607695621199727457748741987285772074410074058835697475105947265625 : Int) * (107364756278921602399225 : Int) * (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 : Int) = (1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625 : Int) * 10605171026568331448619625286366116942125499053627078892785622636648509252074341551617191908110448796512467125320849940687449 * 6384156656479877580061689 := rfl
  have hBridge15 : (q11EdgeS004G034082P02LogP5 * (q11EdgeS004G034082P02LogY ^ 2)) = N3.frac (1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625) (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625 : Int) * 67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 = (1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625 : Int) * 67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 := rfl
  have hBridge19 : (q11EdgeS004G034082P02LogP5 * (q11EdgeS004G034082P02LogY ^ 2)) = q11EdgeS004G034082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02LogY ^ 2) 5 q11EdgeS004G034082P02LogP5 q11EdgeS004G034082P02LogP6 q11EdgeS004G034082P02LogP5_exact hBridge19
def q11EdgeS004G034082P02LogPositive : QI := ⟨((1048911676641 : Rat) / 1099511627776), ((65556979791 : Rat) / 68719476736)⟩
theorem q11EdgeS004G034082P02LogPositive_exact : logPos q11EdgeS004G034082P02LogArgument q11EdgeS004G034082P02LogK = q11EdgeS004G034082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P02LogArgument q11EdgeS004G034082P02LogK q11EdgeS004G034082P02LogDown q11EdgeS004G034082P02LogUp q11EdgeS004G034082P02LogY q11EdgeS004G034082P02LogH0 q11EdgeS004G034082P02LogP6 q11EdgeS004G034082P02LogPositive
    q11EdgeS004G034082P02LogDown_exact q11EdgeS004G034082P02LogUp_exact q11EdgeS004G034082P02LogY_exact q11EdgeS004G034082P02LogH0_exact q11EdgeS004G034082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P02LogDown = N3.frac (1427177244341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P02LogUp = N3.frac (713588622171) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G034082P02LogY = N3.frac (327665616565) (2526688872117) := rfl
  have hBridge7 : q11EdgeS004G034082P02LogH0 = N3.frac (117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764) (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939) := rfl
  have hBridge8 : q11EdgeS004G034082P02LogP6 = N3.frac (1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625) (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1427177244341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1427177244340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2526688872117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2526688872116 rfl
  have hInt15 : (0 : Int) * 2526688872117 ≤ (327665616565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327665616565 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327665616565 : Int) * (117317514456185931750251620444554580478471726030277592762584689979431676807054346969586603217734973001138672036108514784641764 : Int) * (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 : Int) = (38440915708159464005225206806855336009273350818630667290656294105139857549275273141253033646503142871181731419776820440156061793709220660 : Int) * 2526688872117 * 116656881292251645934815878150027286363380489589897867820641849003133601772817757067789110989214936761637138378529349347561939 := rfl
  have hBridge21 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0) = N3.frac (38440915708159464005225206806855336009273350818630667290656294105139857549275273141253033646503142871181731419776820440156061793709220660) (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (38440915708159464005225206806855336009273350818630667290656294105139857549275273141253033646503142871181731419776820440156061793709220660 : Int) * (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 : Int) = (76881831416318928010450413613710672018546701637261334581312588210279715098550546282506067293006285742363462839553640880312123587418441320 : Int) * 1 * 294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) = N3.frac (76881831416318928010450413613710672018546701637261334581312588210279715098550546282506067293006285742363462839553640880312123587418441320) (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (171069655046304651333204399380944544095160352031422486020394595521991255192175028100243996452342677766348331076960995149373230179959217084565741592238599535631237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327665616565 : Int) * (1531688513427902927370349501850006196187599723300721791987159069259117114421624019643938804143944307721340022913005282568054816328369140625 : Int) * (171069655046304651333204399380944544095160352031422486020394595521991255192175028100243996452342677766348331076960995149373230179959217084565741592238599535631237 : Int) = (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125 : Int) * 2526688872117 * 67705073202373749864889051779839605450606946827009840585404075889522094793593147628899518175327379262639594077902030924153566526584698474484488041361 := rfl
  have hBridge31 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) = N3.frac (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125) (171069655046304651333204399380944544095160352031422486020394595521991255192175028100243996452342677766348331076960995149373230179959217084565741592238599535631237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2526688872117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (327665616565 : Int) * (327665616565 : Int) * (6384156656479877580061689 : Int) = (107364756278921602399225 : Int) * 2526688872117 * 2526688872117 := rfl
  have hBridge36 : (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) = N3.frac (107364756278921602399225) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082P02LogY ^ 2) = (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogY) := pow_two q11EdgeS004G034082P02LogY
  have hBridge38 : (q11EdgeS004G034082P02LogY ^ 2) = N3.frac (107364756278921602399225) (6384156656479877580061689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6384156656479877580061689 - (107364756278921602399225 : Int) * 1) * (6384156656479877580061689 : Int) = (6276791900200955977662464 : Int) * 1 * 6384156656479877580061689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2)) = N3.frac (6276791900200955977662464) (6384156656479877580061689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (171069655046304651333204399380944544095160352031422486020394595521991255192175028100243996452342677766348331076960995149373230179959217084565741592238599535631237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6384156656479877580061689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168192712513554698450647826389303757669587786071931220451498193760903485644971849729398928743954837982721333600965175291917456154013730722636347436199490525069312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6276791900200955977662464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125 : Int) * 6384156656479877580061689 * (168192712513554698450647826389303757669587786071931220451498193760903485644971849729398928743954837982721333600965175291917456154013730722636347436199490525069312 : Int) = (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125 : Int) * 171069655046304651333204399380944544095160352031422486020394595521991255192175028100243996452342677766348331076960995149373230179959217084565741592238599535631237 * (6276791900200955977662464 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))) = N3.frac (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125) (168192712513554698450647826389303757669587786071931220451498193760903485644971849729398928743954837982721333600965175291917456154013730722636347436199490525069312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168192712513554698450647826389303757669587786071931220451498193760903485644971849729398928743954837982721333600965175291917456154013730722636347436199490525069312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125 : Int) * (84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 : Int) = (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125 : Int) * 1 * 168192712513554698450647826389303757669587786071931220451498193760903485644971849729398928743954837982721333600965175291917456154013730722636347436199490525069312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2)))) = N3.frac (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125) (84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G034082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G034082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((713588622171 : Int) * 1099511627776 - (1427177244341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G034082P02LogUp - q11EdgeS004G034082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1427177244341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1427177244341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1427177244341 : Int) = (1 : Int) * 1099511627776 * (1427177244341 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082P02LogUp - q11EdgeS004G034082P02LogDown) / q11EdgeS004G034082P02LogDown) = N3.frac (1) (1427177244341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (308353306274850280492854348380390222394244274465207237494413355228323057015781724503898036030583869634989111601769488035182002949025172991499970299699065962627072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((76881831416318928010450413613710672018546701637261334581312588210279715098550546282506067293006285742363462839553640880312123587418441320 : Int) * 84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 - (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125 : Int) * 294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863) * (308353306274850280492854348380390222394244274465207237494413355228323057015781724503898036030583869634989111601769488035182002949025172991499970299699065962627072 : Int) = (80428542782587440367398662489220479805528672426363693252095003571912561826224405239779283408315384581665233139956909903526524621154089730893642089381587338773955 : Int) * 294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 * 84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) = N3.frac (80428542782587440367398662489220479805528672426363693252095003571912561826224405239779283408315384581665233139956909903526524621154089730893642089381587338773955) (308353306274850280492854348380390222394244274465207237494413355228323057015781724503898036030583869634989111601769488035182002949025172991499970299699065962627072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (308353306274850280492854348380390222394244274465207237494413355228323057015781724503898036030583869634989111601769488035182002949025172991499970299699065962627072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (147034314286637439962794470014758216092226159317592257258612325300370720394030439617108362212459502046103053856739753739920617556107126708745942258691342336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((80428542782587440367398662489220479805528672426363693252095003571912561826224405239779283408315384581665233139956909903526524621154089730893642089381587338773955 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 308353306274850280492854348380390222394244274465207237494413355228323057015781724503898036030583869634989111601769488035182002949025172991499970299699065962627072) * (147034314286637439962794470014758216092226159317592257258612325300370720394030439617108362212459502046103053856739753739920617556107126708745942258691342336000000000000000000000 : Int) = (140267738172215082504775844657776878890535094927222562247390282298374192680317502936330002055130970087246639506989423032014575583740347939570292206739975042254542856638941187487 : Int) * 308353306274850280492854348380390222394244274465207237494413355228323057015781724503898036030583869634989111601769488035182002949025172991499970299699065962627072 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) + ((q11EdgeS004G034082P02LogK : Rat) * L2.lo)) = N3.frac (140267738172215082504775844657776878890535094927222562247390282298374192680317502936330002055130970087246639506989423032014575583740347939570292206739975042254542856638941187487) (147034314286637439962794470014758216092226159317592257258612325300370720394030439617108362212459502046103053856739753739920617556107126708745942258691342336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((76881831416318928010450413613710672018546701637261334581312588210279715098550546282506067293006285742363462839553640880312123587418441320 : Int) * 84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 + (501881661137882094371773983623222888422880215742754402881004152991520147044505087765244880024954288600534968815801103269763727964952903963809814453125 : Int) * 294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863) * (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 : Int) = (241285628358803717647229393543840467056296920824394444502625607579119776844486658954316962155781541105544693769082499024527198135397071207909890155348577934290615 : Int) * 294755643817006068718376759264955348694264023853222303520960702308737061062024730274601773956153618717550421644065775912173145475707554863 * 84096356256777349225323913194651878834793893035965610225749096880451742822485924864699464371977418991360666800482587645958728077006865361318173718099745262534656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) = N3.frac (241285628358803717647229393543840467056296920824394444502625607579119776844486658954316962155781541105544693769082499024527198135397071207909890155348577934290615) (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1427177244341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((241285628358803717647229393543840467056296920824394444502625607579119776844486658954316962155781541105544693769082499024527198135397071207909890155348577934290615 : Int) * 1427177244341 + (1 : Int) * 925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216) * (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 : Int) = (241285628359451892162688191968815292945704638313824020328667951872414016520348274248947132392746730593450109106218592475889641942125083100700988682374093843639991 : Int) * 925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 * 1427177244341 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) + ((q11EdgeS004G034082P02LogUp - q11EdgeS004G034082P02LogDown) / q11EdgeS004G034082P02LogDown)) = N3.frac (241285628359451892162688191968815292945704638313824020328667951872414016520348274248947132392746730593450109106218592475889641942125083100700988682374093843639991) (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (441102942859912319888383410044274648276678477952776771775836975901112161182091318851325086637378506138309161570219261219761852668321380126237826776074027008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((241285628359451892162688191968815292945704638313824020328667951872414016520348274248947132392746730593450109106218592475889641942125083100700988682374093843639991 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216) * (441102942859912319888383410044274648276678477952776771775836975901112161182091318851325086637378506138309161570219261219761852668321380126237826776074027008000000000000000000000 : Int) = (420803214522219269359867229913338039268363738188895255959645628875671414154957739996473913549715993196103333187353735850105919388410967282592182516538555033557521387842799933219 : Int) * 925059918824550841478563045141170667182732823395621712483240065684969171047345173511694108091751608904967334805308464105546008847075518974499910899097197887881216 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) + ((q11EdgeS004G034082P02LogUp - q11EdgeS004G034082P02LogDown) / q11EdgeS004G034082P02LogDown)) + ((q11EdgeS004G034082P02LogK : Rat) * L2.hi)) = N3.frac (420803214522219269359867229913338039268363738188895255959645628875671414154957739996473913549715993196103333187353735850105919388410967282592182516538555033557521387842799933219) (441102942859912319888383410044274648276678477952776771775836975901112161182091318851325086637378506138309161570219261219761852668321380126237826776074027008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (147034314286637439962794470014758216092226159317592257258612325300370720394030439617108362212459502046103053856739753739920617556107126708745942258691342336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1048911676641 : Int) * 147034314286637439962794470014758216092226159317592257258612325300370720394030439617108362212459502046103053856739753739920617556107126708745942258691342336000000000000000000000 ≤ (140267738172215082504775844657776878890535094927222562247390282298374192680317502936330002055130970087246639506989423032014575583740347939570292206739975042254542856638941187487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33359366945504050814529310821927287109480702930717630010010844918281463656417970690053662008593041172594133807826145615669196485801293135326632914241223857835233362961772838912 rfl
  have hInt114 : (140267738172215082504775844657776878890535094927222562247390282298374192680317502936330002055130970087246639506989423032014575583740347939570292206739975042254542856638941187487 : Int) * 1099511627776 < ((1048911676641 : Int)+1) * 147034314286637439962794470014758216092226159317592257258612325300370720394030439617108362212459502046103053856739753739920617556107126708745942258691342336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113674947341133389148265159192830928982745456386874627248601480382089256737612468927054700203866460873508920048913608124251421070305833573419309344450118478164766637038227161087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) + ((q11EdgeS004G034082P02LogK : Rat) * L2.lo))) = N3.frac (1048911676641) 1099511627776 := root129_rdn_cert (1048911676641 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (441102942859912319888383410044274648276678477952776771775836975901112161182091318851325086637378506138309161570219261219761852668321380126237826776074027008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1048911676656 : Int)-1) * 441102942859912319888383410044274648276678477952776771775836975901112161182091318851325086637378506138309161570219261219761852668321380126237826776074027008000000000000000000000 < (420803214522219269359867229913338039268363738188895255959645628875671414154957739996473913549715993196103333187353735850105919388410967282592182516538555033557521387842799933219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53338733446074402227857862497593232323981451022686164832278837711420188349607894093509114155044663760610680468861266626716594337895546556533778650755547034971571775126785490943 rfl
  have hInt118 : (420803214522219269359867229913338039268363738188895255959645628875671414154957739996473913549715993196103333187353735850105919388410967282592182516538555033557521387842799933219 : Int) * 1099511627776 ≤ (1048911676656 : Int) * 441102942859912319888383410044274648276678477952776771775836975901112161182091318851325086637378506138309161570219261219761852668321380126237826776074027008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387764209413837917660525547546681415952697026930090606943558138189691972832483424757815972482333842377698481101357994593045258330425833569704048125318479973028428224873214509056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) + ((q11EdgeS004G034082P02LogUp - q11EdgeS004G034082P02LogDown) / q11EdgeS004G034082P02LogDown)) + ((q11EdgeS004G034082P02LogK : Rat) * L2.hi))) = N3.frac (1048911676656) 1099511627776 := root129_rup_cert (1048911676656 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082P02LogPositive.lo = N3.frac (1048911676641) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G034082P02LogPositive.hi = N3.frac (65556979791) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1048911676641 : Int) * 1099511627776 = (1048911676641 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) + ((q11EdgeS004G034082P02LogK : Rat) * L2.lo))) = q11EdgeS004G034082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1048911676656 : Int) * 68719476736 = (65556979791 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P02LogY * q11EdgeS004G034082P02LogP6) / ((1 : Rat) - (q11EdgeS004G034082P02LogY ^ 2))))) + ((q11EdgeS004G034082P02LogUp - q11EdgeS004G034082P02LogDown) / q11EdgeS004G034082P02LogDown)) + ((q11EdgeS004G034082P02LogK : Rat) * L2.hi))) = q11EdgeS004G034082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082P02LogValue : QI := ⟨((1048911676641 : Rat) / 1099511627776), ((65556979791 : Rat) / 68719476736)⟩
theorem q11EdgeS004G034082P02LogValue_exact : logI q11EdgeS004G034082P02LogArgument = q11EdgeS004G034082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P02LogArgument q11EdgeS004G034082P02LogK q11EdgeS004G034082P02LogPositive q11EdgeS004G034082P02LogValue q11EdgeS004G034082P02LogK_exact q11EdgeS004G034082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P02LogArgument = N3.frac (183738017022258297865270406218292629988521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (183738017022258297865270406218292629988521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183738017022258297865270406218292629988520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P02LogPositive.lo = N3.frac (1048911676641) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082P02LogPositive.hi = N3.frac (65556979791) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G034082P02LogValue.lo = N3.frac (1048911676641) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082P02LogValue.hi = N3.frac (65556979791) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1048911676641 : Int) * 1099511627776 = (1048911676641 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082P02LogPositive.lo = q11EdgeS004G034082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65556979791 : Int) * 68719476736 = (65556979791 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G034082P02LogPositive.hi = q11EdgeS004G034082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P02AtanMagnitude : Rat := ((338341376487767947789 : Rat) / 263178893490000000000)
def q11EdgeS004G034082P02AtanReduced : Rat := ((263178893490000000000 : Rat) / 338341376487767947789)
def q11EdgeS004G034082P02AtanRatio : Rat := ((37691444496696156633 : Rat) / 2142902186421071791156)
def q11EdgeS004G034082P02AtanDown : Rat := ((9669639089 : Rat) / 549755813888)
def q11EdgeS004G034082P02AtanUp : Rat := ((19339278179 : Rat) / 1099511627776)
def q11EdgeS004G034082P02AtanIndex : Nat := 3
theorem q11EdgeS004G034082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P02AtanArgument = q11EdgeS004G034082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P02AtanArgument = N3.frac (338341376487767947789) (263178893490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (0 : Int) * 263178893490000000000 ≤ (338341376487767947789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338341376487767947789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P02AtanMagnitude = N3.frac (338341376487767947789) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (338341376487767947789 : Int) * 263178893490000000000 = (338341376487767947789 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P02AtanArgument = q11EdgeS004G034082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P02AtanMagnitude = q11EdgeS004G034082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P02AtanMagnitude = N3.frac (338341376487767947789) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (1 : Int) * 263178893490000000000 < (338341376487767947789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75162482997767947788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263178893490000000000 * (338341376487767947789 : Int) = (263178893490000000000 : Int) * 1 * (338341376487767947789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082P02AtanMagnitude) = N3.frac (263178893490000000000) (338341376487767947789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082P02AtanReduced = N3.frac (263178893490000000000) (338341376487767947789) := rfl
  have hInt14 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263178893490000000000 : Int) * 338341376487767947789 = (263178893490000000000 : Int) * 338341376487767947789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082P02AtanMagnitude) = q11EdgeS004G034082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082P02AtanIndex_exact : atIdx q11EdgeS004G034082P02AtanReduced = q11EdgeS004G034082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P02AtanReduced = N3.frac (263178893490000000000) (338341376487767947789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (338341376487767947789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338341376487767947788 rfl
  have hInt12 : (1 : Int) * 338341376487767947789 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1767089771432232052211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (338341376487767947789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338341376487767947788 rfl
  have hInt24 : (3 : Int) * 338341376487767947789 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1090407018456696156633 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (338341376487767947789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338341376487767947788 rfl
  have hInt36 : (5 : Int) * 338341376487767947789 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413724265481160261055 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P02AtanIndex]
theorem q11EdgeS004G034082P02AtanRatio_exact : (q11EdgeS004G034082P02AtanReduced - (q11EdgeS004G034082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P02AtanReduced * ((q11EdgeS004G034082P02AtanIndex : Rat) / 4)) = q11EdgeS004G034082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P02AtanReduced = N3.frac (263178893490000000000) (338341376487767947789) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1353365505951071791156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263178893490000000000 : Int) * 4 - (3 : Int) * 338341376487767947789) * (1353365505951071791156 : Int) = (37691444496696156633 : Int) * 338341376487767947789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P02AtanReduced - ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (37691444496696156633) (1353365505951071791156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263178893490000000000 : Int) * (3 : Int) * (338341376487767947789 : Int) = (197384170117500000000 : Int) * 338341376487767947789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P02AtanReduced * ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (197384170117500000000) (338341376487767947789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 338341376487767947789 + (197384170117500000000 : Int) * 1) * (338341376487767947789 : Int) = (535725546605267947789 : Int) * 1 * 338341376487767947789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P02AtanReduced * ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (535725546605267947789) (338341376487767947789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1353365505951071791156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (338341376487767947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2142902186421071791156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (535725546605267947789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37691444496696156633 : Int) * 338341376487767947789 * (2142902186421071791156 : Int) = (37691444496696156633 : Int) * 1353365505951071791156 * (535725546605267947789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P02AtanReduced - ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P02AtanReduced * ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37691444496696156633) (2142902186421071791156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P02AtanRatio = N3.frac (37691444496696156633) (2142902186421071791156) := rfl
  have hInt35 : (2142902186421071791156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2142902186421071791156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37691444496696156633 : Int) * 2142902186421071791156 = (37691444496696156633 : Int) * 2142902186421071791156 := rfl
  have hBridge38 : ((q11EdgeS004G034082P02AtanReduced - ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P02AtanReduced * ((q11EdgeS004G034082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P02AtanDown_exact : rdn q11EdgeS004G034082P02AtanRatio = q11EdgeS004G034082P02AtanDown := by
  have hBridge1 : q11EdgeS004G034082P02AtanRatio = N3.frac (37691444496696156633) (2142902186421071791156) := rfl
  have hInt2 : 0 < (2142902186421071791156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19339278178 : Int) * 2142902186421071791156 ≤ (37691444496696156633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349626623558285244440 rfl
  have hInt4 : (37691444496696156633 : Int) * 1099511627776 < ((19339278178 : Int)+1) * 2142902186421071791156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1793275562862786546715 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P02AtanRatio) = N3.frac (19339278178) 1099511627776 := root129_rdn_cert (19339278178 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19339278178 : Int) * 549755813888 = (9669639089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P02AtanRatio) = q11EdgeS004G034082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P02AtanUp_exact : rup q11EdgeS004G034082P02AtanRatio = q11EdgeS004G034082P02AtanUp := by
  have hBridge1 : q11EdgeS004G034082P02AtanRatio = N3.frac (37691444496696156633) (2142902186421071791156) := rfl
  have hInt2 : 0 < (2142902186421071791156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19339278179 : Int)-1) * 2142902186421071791156 < (37691444496696156633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349626623558285244439 rfl
  have hInt4 : (37691444496696156633 : Int) * 1099511627776 ≤ (19339278179 : Int) * 2142902186421071791156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1793275562862786546716 rfl
  have hBridge5 : (rup q11EdgeS004G034082P02AtanRatio) = N3.frac (19339278179) 1099511627776 := root129_rup_cert (19339278179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P02AtanUp = N3.frac (19339278179) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19339278179 : Int) * 1099511627776 = (19339278179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P02AtanRatio) = q11EdgeS004G034082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P02AtanH0 : Rat := ((794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807 : Rat) / (315 * 2 ^ 390))
def q11EdgeS004G034082P02AtanH1 : Rat := ((875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193 : Rat) / (315 * 2 ^ 312))
def q11EdgeS004G034082P02AtanH2 : Rat := ((1738855834696755171906755588576567296558505187990782081052170077563981647 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G034082P02AtanH3 : Rat := ((821896906520478227348594111266003301727605810909 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G034082P02AtanH4 : Rat := ((302154953332656961790245 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G034082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P02AtanP1 : Rat := ((93501920111516749921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G034082P02AtanP2 : Rat := ((8742609064540460471982682152942853506241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G034082P02AtanP3 : Rat := ((817450734318884320521913267290168845804823551379615609756961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G034082P02AtanP4 : Rat := ((76433213255385025338471127604474194235784735834694426328978275355494947425950081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G034082P02AtanP5 : Rat := ((7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G034082P02AtanP6 : Rat := ((668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G034082P02AtanH6_exact : hsum (-q11EdgeS004G034082P02AtanDown ^ 2) 6 0 = q11EdgeS004G034082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge8 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (-93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P02AtanH5_exact : hsum (-q11EdgeS004G034082P02AtanDown ^ 2) 5 1 = q11EdgeS004G034082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge8 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (-93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-93501920111516749921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH6)) = q11EdgeS004G034082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P02AtanDown ^ 2) 5 0 q11EdgeS004G034082P02AtanH6 q11EdgeS004G034082P02AtanH5 q11EdgeS004G034082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6f9e0232d73d1075 : q11EdgeS004G034082P02AtanH4 = N3.frac (302154953332656961790245) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanH4_exact : hsum (-q11EdgeS004G034082P02AtanDown ^ 2) 4 2 = q11EdgeS004G034082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge8 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (-93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P02AtanH4 = N3.frac (302154953332656961790245) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f9e0232d73d1075
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-93501920111516749921 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-8500174555592431811 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH5) = N3.frac (-8500174555592431811) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-8500174555592431811 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302154953332656961790245 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH5)) = N3.frac (302154953332656961790245) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302154953332656961790245 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302154953332656961790245 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH5)) = q11EdgeS004G034082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P02AtanDown ^ 2) 4 1 q11EdgeS004G034082P02AtanH5 q11EdgeS004G034082P02AtanH4 q11EdgeS004G034082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dcee073fc108d26f : q11EdgeS004G034082P02AtanH3 = N3.frac (821896906520478227348594111266003301727605810909) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanH3_exact : hsum (-q11EdgeS004G034082P02AtanDown ^ 2) 3 3 = q11EdgeS004G034082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge8 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (-93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P02AtanH3 = N3.frac (821896906520478227348594111266003301727605810909) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dcee073fc108d26f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P02AtanH4 = N3.frac (302154953332656961790245) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f9e0232d73d1075
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-93501920111516749921 : Int) * (302154953332656961790245 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-28252068307809162996943876700842404122320645 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH4) = N3.frac (-28252068307809162996943876700842404122320645) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-28252068307809162996943876700842404122320645 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821896906520478227348594111266003301727605810909 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH4)) = N3.frac (821896906520478227348594111266003301727605810909) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821896906520478227348594111266003301727605810909 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821896906520478227348594111266003301727605810909 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH4)) = q11EdgeS004G034082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P02AtanDown ^ 2) 3 2 q11EdgeS004G034082P02AtanH4 q11EdgeS004G034082P02AtanH3 q11EdgeS004G034082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_21311b842849baf0 : q11EdgeS004G034082P02AtanH2 = N3.frac (1738855834696755171906755588576567296558505187990782081052170077563981647) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanH2_exact : hsum (-q11EdgeS004G034082P02AtanDown ^ 2) 2 4 = q11EdgeS004G034082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge8 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (-93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P02AtanH2 = N3.frac (1738855834696755171906755588576567296558505187990782081052170077563981647) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21311b842849baf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P02AtanH3 = N3.frac (821896906520478227348594111266003301727605810909) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dcee073fc108d26f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-93501920111516749921 : Int) * (821896906520478227348594111266003301727605810909 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-76848938893380505360577743448623491834854599231066169757205366688189 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH3) = N3.frac (-76848938893380505360577743448623491834854599231066169757205366688189) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-76848938893380505360577743448623491834854599231066169757205366688189 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738855834696755171906755588576567296558505187990782081052170077563981647 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH3)) = N3.frac (1738855834696755171906755588576567296558505187990782081052170077563981647) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738855834696755171906755588576567296558505187990782081052170077563981647 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738855834696755171906755588576567296558505187990782081052170077563981647 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH3)) = q11EdgeS004G034082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P02AtanDown ^ 2) 2 3 q11EdgeS004G034082P02AtanH3 q11EdgeS004G034082P02AtanH2 q11EdgeS004G034082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_765f56f9c1791e40 : q11EdgeS004G034082P02AtanH1 = N3.frac (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanH1_exact : hsum (-q11EdgeS004G034082P02AtanDown ^ 2) 1 5 = q11EdgeS004G034082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge8 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (-93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P02AtanH1 = N3.frac (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_765f56f9c1791e40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P02AtanH2 = N3.frac (1738855834696755171906755588576567296558505187990782081052170077563981647) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21311b842849baf0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-93501920111516749921 : Int) * (1738855834696755171906755588576567296558505187990782081052170077563981647 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-162586359341260777609761469878328136939191846978040933874722660204684009933323954205532699887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH2) = N3.frac (-162586359341260777609761469878328136939191846978040933874722660204684009933323954205532699887) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-162586359341260777609761469878328136939191846978040933874722660204684009933323954205532699887 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH2)) = N3.frac (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH2)) = q11EdgeS004G034082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P02AtanDown ^ 2) 1 4 q11EdgeS004G034082P02AtanH2 q11EdgeS004G034082P02AtanH1 q11EdgeS004G034082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8242a5f467ee53af : q11EdgeS004G034082P02AtanH0 = N3.frac (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanH0_exact : hsum (-q11EdgeS004G034082P02AtanDown ^ 2) 0 6 = q11EdgeS004G034082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge8 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (-93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P02AtanH0 = N3.frac (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8242a5f467ee53af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P02AtanH1 = N3.frac (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_765f56f9c1791e40
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-93501920111516749921 : Int) * (875925846342594515204723360201227031368076334900867821739716561798127625392282526641150010770193 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-81900748508337968509038212290057680866362403114213142140859559986747564354682909910311417061852870129466069381904753 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH1) = N3.frac (-81900748508337968509038212290057680866362403114213142140859559986747564354682909910311417061852870129466069381904753) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-81900748508337968509038212290057680866362403114213142140859559986747564354682909910311417061852870129466069381904753 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH1)) = N3.frac (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P02AtanDown ^ 2)) * q11EdgeS004G034082P02AtanH1)) = q11EdgeS004G034082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P02AtanDown ^ 2) 0 5 q11EdgeS004G034082P02AtanH1 q11EdgeS004G034082P02AtanH0 q11EdgeS004G034082P02AtanH1_exact hBridge33
theorem q11EdgeS004G034082P02AtanP0_exact : (q11EdgeS004G034082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_26591cd6e15d7e09 : q11EdgeS004G034082P02AtanP1 = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanP1_exact : (q11EdgeS004G034082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P02AtanP1 = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26591cd6e15d7e09
  have hBridge2 : q11EdgeS004G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge10 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (93501920111516749921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02AtanP0 * (q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93501920111516749921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (93501920111516749921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P02AtanP0 * (q11EdgeS004G034082P02AtanDown ^ 2)) = q11EdgeS004G034082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02AtanDown ^ 2) 0 q11EdgeS004G034082P02AtanP0 q11EdgeS004G034082P02AtanP1 q11EdgeS004G034082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d37ac18026c5acb2 : q11EdgeS004G034082P02AtanP2 = N3.frac (8742609064540460471982682152942853506241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanP2_exact : (q11EdgeS004G034082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P02AtanP2 = N3.frac (8742609064540460471982682152942853506241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d37ac18026c5acb2
  have hBridge2 : q11EdgeS004G034082P02AtanP1 = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26591cd6e15d7e09
  have hBridge3 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge10 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93501920111516749921 : Int) * (93501920111516749921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8742609064540460471982682152942853506241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02AtanP1 * (q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (8742609064540460471982682152942853506241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8742609064540460471982682152942853506241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8742609064540460471982682152942853506241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P02AtanP1 * (q11EdgeS004G034082P02AtanDown ^ 2)) = q11EdgeS004G034082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02AtanDown ^ 2) 1 q11EdgeS004G034082P02AtanP1 q11EdgeS004G034082P02AtanP2 q11EdgeS004G034082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bdee6d31fc6aa179 : q11EdgeS004G034082P02AtanP3 = N3.frac (817450734318884320521913267290168845804823551379615609756961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanP3_exact : (q11EdgeS004G034082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P02AtanP3 = N3.frac (817450734318884320521913267290168845804823551379615609756961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdee6d31fc6aa179
  have hBridge2 : q11EdgeS004G034082P02AtanP2 = N3.frac (8742609064540460471982682152942853506241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d37ac18026c5acb2
  have hBridge3 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge10 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8742609064540460471982682152942853506241 : Int) * (93501920111516749921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (817450734318884320521913267290168845804823551379615609756961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02AtanP2 * (q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (817450734318884320521913267290168845804823551379615609756961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (817450734318884320521913267290168845804823551379615609756961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (817450734318884320521913267290168845804823551379615609756961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P02AtanP2 * (q11EdgeS004G034082P02AtanDown ^ 2)) = q11EdgeS004G034082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02AtanDown ^ 2) 2 q11EdgeS004G034082P02AtanP2 q11EdgeS004G034082P02AtanP3 q11EdgeS004G034082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7015d14745850dc : q11EdgeS004G034082P02AtanP4 = N3.frac (76433213255385025338471127604474194235784735834694426328978275355494947425950081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanP4_exact : (q11EdgeS004G034082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P02AtanP4 = N3.frac (76433213255385025338471127604474194235784735834694426328978275355494947425950081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7015d14745850dc
  have hBridge2 : q11EdgeS004G034082P02AtanP3 = N3.frac (817450734318884320521913267290168845804823551379615609756961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdee6d31fc6aa179
  have hBridge3 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge10 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (817450734318884320521913267290168845804823551379615609756961 : Int) * (93501920111516749921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (76433213255385025338471127604474194235784735834694426328978275355494947425950081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02AtanP3 * (q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (76433213255385025338471127604474194235784735834694426328978275355494947425950081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76433213255385025338471127604474194235784735834694426328978275355494947425950081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (76433213255385025338471127604474194235784735834694426328978275355494947425950081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P02AtanP3 * (q11EdgeS004G034082P02AtanDown ^ 2)) = q11EdgeS004G034082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02AtanDown ^ 2) 3 q11EdgeS004G034082P02AtanP3 q11EdgeS004G034082P02AtanP4 q11EdgeS004G034082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e49ac05b780feb0 : q11EdgeS004G034082P02AtanP5 = N3.frac (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanP5_exact : (q11EdgeS004G034082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P02AtanP5 = N3.frac (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5e49ac05b780feb0
  have hBridge2 : q11EdgeS004G034082P02AtanP4 = N3.frac (76433213255385025338471127604474194235784735834694426328978275355494947425950081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7015d14745850dc
  have hBridge3 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge10 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76433213255385025338471127604474194235784735834694426328978275355494947425950081 : Int) * (93501920111516749921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02AtanP4 * (q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P02AtanP4 * (q11EdgeS004G034082P02AtanDown ^ 2)) = q11EdgeS004G034082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02AtanDown ^ 2) 4 q11EdgeS004G034082P02AtanP4 q11EdgeS004G034082P02AtanP5 q11EdgeS004G034082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f9ecc5d38f31271b : q11EdgeS004G034082P02AtanP6 = N3.frac (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanP6_exact : (q11EdgeS004G034082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P02AtanP6 = N3.frac (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f9ecc5d38f31271b
  have hBridge2 : q11EdgeS004G034082P02AtanP5 = N3.frac (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5e49ac05b780feb0
  have hBridge3 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9669639089 : Int) * (9669639089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93501920111516749921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P02AtanDown ^ 2) = (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanDown) := pow_two q11EdgeS004G034082P02AtanDown
  have hBridge10 : (q11EdgeS004G034082P02AtanDown ^ 2) = N3.frac (93501920111516749921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7146652199671533736654934472821870869045834026526717570324685920408688542885997822934237848706693601 : Int) * (93501920111516749921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P02AtanP5 * (q11EdgeS004G034082P02AtanDown ^ 2)) = N3.frac (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P02AtanP5 * (q11EdgeS004G034082P02AtanDown ^ 2)) = q11EdgeS004G034082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P02AtanDown ^ 2) 5 q11EdgeS004G034082P02AtanP5 q11EdgeS004G034082P02AtanP6 q11EdgeS004G034082P02AtanP5_exact hBridge19
def q11EdgeS004G034082P02AtanSeries : QI := ⟨((30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021 : Rat) / (4095 * 2 ^ 507)), ((30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS004G034082P02AtanShifted : QI := ⟨((108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357 : Rat) / (390529632568359375 * 2 ^ 507)), ((108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G034082P02AtanPositive : QI := ⟨((148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357 : Rat) / (390529632568359375 * 2 ^ 507)), ((148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G034082P02AtanValue : QI := ⟨((1000234590367 : Rat) / 1099511627776), ((1000234590369 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8aaa98ba9a50debc : q11EdgeS004G034082P02AtanSeries.lo = N3.frac (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa1ce60f6775426c : q11EdgeS004G034082P02AtanSeries.hi = N3.frac (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanSeries_exact : atser q11EdgeS004G034082P02AtanRatio = q11EdgeS004G034082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P02AtanRatio q11EdgeS004G034082P02AtanDown q11EdgeS004G034082P02AtanUp q11EdgeS004G034082P02AtanH0 q11EdgeS004G034082P02AtanP6 q11EdgeS004G034082P02AtanSeries
    q11EdgeS004G034082P02AtanDown_exact q11EdgeS004G034082P02AtanUp_exact q11EdgeS004G034082P02AtanH0_exact q11EdgeS004G034082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P02AtanDown = N3.frac (9669639089) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082P02AtanUp = N3.frac (19339278179) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P02AtanH0 = N3.frac (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8242a5f467ee53af
  have hBridge7 : q11EdgeS004G034082P02AtanP6 = N3.frac (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f9ecc5d38f31271b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9669639089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9669639089 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (9669639089 : Int) * (794262544170804362951036410206605196629541181289469191683696735469607003349029083016201296281418046448532154215203505807 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (7680232144042598960563085065196028175319542458731886719965907677318604651051925531331286074815270286288744145072707937841205689823 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanH0) = N3.frac (7680232144042598960563085065196028175319542458731886719965907677318604651051925531331286074815270286288744145072707937841205689823) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9669639089 : Int) * (668225703038483199845145736736095742924172594364318237146145600470074294000928567912766975423453209148171303581487955521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6461501378375423220492419962845054673026074481447752732743941303990807168005457082586082687702925478541649629979641631488554960369 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanP6) = N3.frac (6461501378375423220492419962845054673026074481447752732743941303990807168005457082586082687702925478541649629979641631488554960369) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6461501378375423220492419962845054673026074481447752732743941303990807168005457082586082687702925478541649629979641631488554960369 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6461501378375423220492419962845054673026074481447752732743941303990807168005457082586082687702925478541649629979641631488554960369 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanP6) / (13 : Rat)) = N3.frac (6461501378375423220492419962845054673026074481447752732743941303990807168005457082586082687702925478541649629979641631488554960369) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((7680232144042598960563085065196028175319542458731886719965907677318604651051925531331286074815270286288744145072707937841205689823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6461501378375423220492419962845054673026074481447752732743941303990807168005457082586082687702925478541649629979641631488554960369 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanH0) - ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanP6) / (13 : Rat))) = N3.frac (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((7680232144042598960563085065196028175319542458731886719965907677318604651051925531331286074815270286288744145072707937841205689823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6461501378375423220492419962845054673026074481447752732743941303990807168005457082586082687702925478541649629979641631488554960369 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (30175700553593788906481111904273327934134275176129441589518507105672104995913850093310659013897734053532609870658644370498051045613523507526295282422468491 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanH0) + ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanP6) / (13 : Rat))) = N3.frac (30175700553593788906481111904273327934134275176129441589518507105672104995913850093310659013897734053532609870658644370498051045613523507526295282422468491) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19339278179 : Int) * 549755813888 - (9669639089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G034082P02AtanUp - q11EdgeS004G034082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((30175700553593788906481111904273327934134275176129441589518507105672104995913850093310659013897734053532609870658644370498051045613523507526295282422468491 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanH0) + ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P02AtanUp - q11EdgeS004G034082P02AtanDown)) = N3.frac (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082P02AtanSeries.lo = N3.frac (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aaa98ba9a50debc
  have hBridge52 : q11EdgeS004G034082P02AtanSeries.hi = N3.frac (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa1ce60f6775426c
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanH0) - ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanP6) / (13 : Rat))) = q11EdgeS004G034082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanH0) + ((q11EdgeS004G034082P02AtanDown * q11EdgeS004G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P02AtanUp - q11EdgeS004G034082P02AtanDown)) = q11EdgeS004G034082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0cdc9392466f3f34 : q11EdgeS004G034082P02AtanShifted.lo = N3.frac (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b0f0638d2bafbf4 : q11EdgeS004G034082P02AtanShifted.hi = N3.frac (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanShifted_exact : atanS q11EdgeS004G034082P02AtanReduced = q11EdgeS004G034082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P02AtanReduced q11EdgeS004G034082P02AtanRatio q11EdgeS004G034082P02AtanIndex q11EdgeS004G034082P02AtanSeries q11EdgeS004G034082P02AtanShifted
    q11EdgeS004G034082P02AtanIndex_exact q11EdgeS004G034082P02AtanRatio_exact q11EdgeS004G034082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P02AtanSeries.lo = N3.frac (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aaa98ba9a50debc
  have hBridge9 : q11EdgeS004G034082P02AtanSeries.hi = N3.frac (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa1ce60f6775426c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (30175700553593788906477041158404951417505364951552849205074500678748792911692221410289144805381890615570580638565391527446569806346636333298457492797436021 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P02AtanSeries.lo) = N3.frac (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (30175700555154282108818024524818694225150268342882433458929280648490494613792987943709455426787462263010759238566297114997826450979351078376720761954848651 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P02AtanSeries.hi) = N3.frac (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P02AtanShifted.lo = N3.frac (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0cdc9392466f3f34
  have hBridge21 : q11EdgeS004G034082P02AtanShifted.hi = N3.frac (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b0f0638d2bafbf4
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P02AtanSeries.lo) = q11EdgeS004G034082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P02AtanSeries.hi) = q11EdgeS004G034082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0391452857e84dac : q11EdgeS004G034082P02AtanPositive.lo = N3.frac (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc01f397df8f1379 : q11EdgeS004G034082P02AtanPositive.hi = N3.frac (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P02AtanPositive_exact : atanP q11EdgeS004G034082P02AtanMagnitude = q11EdgeS004G034082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P02AtanMagnitude q11EdgeS004G034082P02AtanReduced q11EdgeS004G034082P02AtanShifted q11EdgeS004G034082P02AtanPositive
    q11EdgeS004G034082P02AtanReduced_exact q11EdgeS004G034082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P02AtanMagnitude = N3.frac (338341376487767947789) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (1 : Int) * 263178893490000000000 < (338341376487767947789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75162482997767947788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082P02AtanShifted.lo = N3.frac (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0cdc9392466f3f34
  have hBridge24 : q11EdgeS004G034082P02AtanShifted.hi = N3.frac (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b0f0638d2bafbf4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (108173590081871343268091990774321132151991994326709024519132784399097258729743487709545404962609896956946537166189588541614500387489454171170803220177898425655732025191323 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P02AtanShifted.hi) = N3.frac (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (108173590081722523039128447474889466299423270943490379554391968753441089358886599078018307249890070653261559305586785167270297830022468789863348673597726466959096523232357 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P02AtanShifted.lo) = N3.frac (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082P02AtanPositive.lo = N3.frac (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0391452857e84dac
  have hBridge46 : q11EdgeS004G034082P02AtanPositive.hi = N3.frac (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc01f397df8f1379
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P02AtanShifted.hi) = q11EdgeS004G034082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P02AtanShifted.lo) = q11EdgeS004G034082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082P02AtanValue_exact : atanI q11EdgeS004G034082P02AtanArgument = q11EdgeS004G034082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P02AtanArgument q11EdgeS004G034082P02AtanMagnitude q11EdgeS004G034082P02AtanPositive q11EdgeS004G034082P02AtanValue
    q11EdgeS004G034082P02AtanMagnitude_exact q11EdgeS004G034082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P02AtanArgument = N3.frac (338341376487767947789) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (0 : Int) * 263178893490000000000 ≤ (338341376487767947789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338341376487767947789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P02AtanPositive.lo = N3.frac (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0391452857e84dac
  have hBridge10 : q11EdgeS004G034082P02AtanPositive.hi = N3.frac (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc01f397df8f1379
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1000234590367 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136047842285820562309229739517599856244116412209473177781129497633755051269294837083824120374909693569518629335626045973918032637787619193986462441974717952581439200428032 rfl
  have hInt13 : (148855140591740350290734454403517540354771065131875032630722754559893965016091713513472683057852276244033097355270961600544470842310484742704194249400126078777472428512357 : Int) * 1099511627776 < ((1000234590367 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27581729727542486490868060879238748838002108036453950062304073561968433792681997660401844323266301590794859086033603571769768455417955568628043423241282047418560799571967 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P02AtanPositive.lo) = N3.frac (1000234590367) 1099511627776 := root129_rdn_cert (1000234590367 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1000234590369 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136047843365723113411415733409141409862629826449733188169817875852693493092099859857609644139525228351392504512250935542157163162721901372351709974486358753302699707465727 rfl
  have hInt17 : (148855140591889170520516145563016021451340277517077870620874162806779770026165770000978398195881986721439205039364644950690240841885768371740087801446325911287180459797403 : Int) * 1099511627776 ≤ (1000234590369 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27581728647639935388682066987697195219488693796193939673615695343029991969876974886616320558650766808920983909408714003530637930483673390262795890729641246697300292534272 rfl
  have hBridge18 : (rup q11EdgeS004G034082P02AtanPositive.hi) = N3.frac (1000234590369) 1099511627776 := root129_rup_cert (1000234590369 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P02AtanValue.lo = N3.frac (1000234590367) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082P02AtanValue.hi = N3.frac (1000234590369) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1000234590367 : Int) * 1099511627776 = (1000234590367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P02AtanPositive.lo) = q11EdgeS004G034082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1000234590369 : Int) * 1099511627776 = (1000234590369 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P02AtanPositive.hi) = q11EdgeS004G034082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P02 : EV := ⟨⟨((258140495463 : Rat) / 1099511627776), ((64535123869 : Rat) / 274877906944)⟩, ⟨((1048911676641 : Rat) / 2199023255552), ((65556979791 : Rat) / 137438953472)⟩, ⟨((1000234590367 : Rat) / 1099511627776), ((1000234590369 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082P02AtU_exact : edge q11EdgeS004G034082P02U q11EdgeS004G034082Y = q11EdgeS004G034082P02 := by
  refine q11Edge082_exact q11EdgeS004G034082P02U q11EdgeS004G034082Y q11EdgeS004G034082P02LogArgument q11EdgeS004G034082P02AtanArgument q11EdgeS004G034082P02LogValue q11EdgeS004G034082P02AtanValue q11EdgeS004G034082P02
    q11EdgeS004G034082P02LogArgument_exact q11EdgeS004G034082P02AtanArgument_exact q11EdgeS004G034082P02LogValue_exact q11EdgeS004G034082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P02U = N3.frac (338341376487767947789) (266039101064644805000) := rfl
  have hBridge5 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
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
  have hInt17 : 0 < (266039101064644805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266039101064644804999 rfl
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (338341376487767947789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338341376487767947789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P02LogValue.lo = N3.frac (1048911676641) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082P02LogValue.hi = N3.frac (65556979791) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1048911676641 : Int) * (2199023255552 : Int) = (1048911676641 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.lo) = N3.frac (1048911676641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (65556979791 : Int) * (137438953472 : Int) = (65556979791 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.hi) = N3.frac (65556979791) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P02AtanValue.lo = N3.frac (1000234590367) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082P02AtanValue.hi = N3.frac (1000234590369) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1048911676641 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1150111578911 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1150111578911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (338341376487767947789 : Int) * (-1150111578911 : Int) * (585026170127302768297624207360000 : Int) = (-389130334723267886109785001477779 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.lo) - (1 : Rat))) = N3.frac (-389130334723267886109785001477779) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (1000234590367 : Int) * (457051695411955287732518912 : Int) = (411313488630016364079421875 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.lo) = N3.frac (411313488630016364079421875) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-389130334723267886109785001477779 : Int) * 457051695411955287732518912 + (411313488630016364079421875 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (137350930723153059911874998522221 : Int) * 585026170127302768297624207360000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.lo)) = N3.frac (137350930723153059911874998522221) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((65556979791 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-71881973681 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.hi) - (1 : Rat)) = N3.frac (-71881973681) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (36564135632956423018601512960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (338341376487767947789 : Int) * (-71881973681 : Int) * (36564135632956423018601512960000 : Int) = (-24320645919887047841404280141309 : Int) * 266039101064644805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.hi) - (1 : Rat))) = N3.frac (-24320645919887047841404280141309) (36564135632956423018601512960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (1000234590369 : Int) * (457051695411955287732518912 : Int) = (411313488630838798121578125 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.hi) = N3.frac (411313488630838798121578125) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36564135632956423018601512960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (36564135632956423018601512960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-24320645919887047841404280141309 : Int) * 457051695411955287732518912 + (411313488630838798121578125 : Int) * 36564135632956423018601512960000) * (36564135632956423018601512960000 : Int) = (8584433170580056008321969858691 : Int) * 36564135632956423018601512960000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.hi)) = N3.frac (8584433170580056008321969858691) (36564135632956423018601512960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (258140495463 : Int) * 585026170127302768297624207360000 ≤ (137350930723153059911874998522221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479363322740728803711755009130496 rfl
  have hInt80 : (137350930723153059911874998522221 : Int) * 1099511627776 < ((258140495463 : Int)+1) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105662847386573964585869198229503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.lo))) = N3.frac (258140495463) 1099511627776 := root129_rdn_cert (258140495463 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36564135632956423018601512960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((258140495476 : Int)-1) * 36564135632956423018601512960000 < (8584433170580056008321969858691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12292278725848384553116254601215 rfl
  have hInt84 : (8584433170580056008321969858691 : Int) * 1099511627776 ≤ (258140495476 : Int) * 36564135632956423018601512960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24271856907108038465485258358784 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.hi))) = N3.frac (258140495476) 1099511627776 := root129_rup_cert (258140495476 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P02.g.lo = N3.frac (258140495463) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (258140495463 : Int) * 1099511627776 = (258140495463 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.lo))) = q11EdgeS004G034082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P02.g.hi = N3.frac (64535123869) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (258140495476 : Int) * 274877906944 = (64535123869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P02AtanValue.hi))) = q11EdgeS004G034082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P02.l.lo = N3.frac (1048911676641) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048911676641 : Int) * 2199023255552 = (1048911676641 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.lo) = q11EdgeS004G034082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P02.l.hi = N3.frac (65556979791) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (65556979791 : Int) * 137438953472 = (65556979791 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P02LogValue.hi) = q11EdgeS004G034082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P02.a.lo = N3.frac (1000234590367) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000234590367 : Int) * 1099511627776 = (1000234590367 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082P02AtanValue.lo = q11EdgeS004G034082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P02.a.hi = N3.frac (1000234590369) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1000234590369 : Int) * 1099511627776 = (1000234590369 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082P02AtanValue.hi = q11EdgeS004G034082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P02_exact : edge (q11EdgeS004G034082X - pinnedEdge 2) q11EdgeS004G034082Y = q11EdgeS004G034082P02 := by
  rw [q11EdgeS004G034082P02U_exact]
  exact q11EdgeS004G034082P02AtU_exact

end Li2Lean.P0.Q11Data
end
