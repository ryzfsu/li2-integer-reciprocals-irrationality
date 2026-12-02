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
def q11EdgeS004G034082P04U : Rat := ((271831601221606746539 : Rat) / 266039101064644805000)
def q11EdgeS004G034082P04LogArgument : Rat := ((143155549401323398837404707989600588478521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082P04AtanArgument : Rat := ((271831601221606746539 : Rat) / 263178893490000000000)
theorem q11EdgeS004G034082P04U_exact : q11EdgeS004G034082X - pinnedEdge 4 = q11EdgeS004G034082P04U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (24 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (271831601221606746539 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 4) = N3.frac (271831601221606746539) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P04U = N3.frac (271831601221606746539) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271831601221606746539 : Int) * 266039101064644805000 = (271831601221606746539 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 4) = q11EdgeS004G034082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P04LogArgument_exact : q11EdgeS004G034082P04U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P04LogArgument := by
  have hBridge1 : q11EdgeS004G034082P04U = N3.frac (271831601221606746539) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (271831601221606746539 : Int) * (271831601221606746539 : Int) * (70776803295284292617219560813488025000000 : Int) = (73892419422702634457304707989600588478521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082P04U * q11EdgeS004G034082P04U) = N3.frac (73892419422702634457304707989600588478521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04U ^ 2) = (q11EdgeS004G034082P04U * q11EdgeS004G034082P04U) := pow_two q11EdgeS004G034082P04U
  have hBridge8 : (q11EdgeS004G034082P04U ^ 2) = N3.frac (73892419422702634457304707989600588478521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((73892419422702634457304707989600588478521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (143155549401323398837404707989600588478521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P04U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (143155549401323398837404707989600588478521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P04LogArgument = N3.frac (143155549401323398837404707989600588478521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143155549401323398837404707989600588478521 : Int) * 70776803295284292617219560813488025000000 = (143155549401323398837404707989600588478521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082P04U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P04AtanArgument_exact : q11EdgeS004G034082P04U / q11EdgeS004G034082Y = q11EdgeS004G034082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P04U = N3.frac (271831601221606746539) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (271831601221606746539 : Int) * 53207820212928961 * (263178893490000000000 : Int) = (271831601221606746539 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P04U / q11EdgeS004G034082Y) = N3.frac (271831601221606746539) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P04AtanArgument = N3.frac (271831601221606746539) (263178893490000000000) := rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (271831601221606746539 : Int) * 263178893490000000000 = (271831601221606746539 : Int) * 263178893490000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P04U / q11EdgeS004G034082Y) = q11EdgeS004G034082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P04LogK : Int := 1
def q11EdgeS004G034082P04LogDown : Rat := ((34748582829 : Rat) / 34359738368)
def q11EdgeS004G034082P04LogUp : Rat := ((1111954650529 : Rat) / 1099511627776)
def q11EdgeS004G034082P04LogY : Rat := ((388844461 : Rat) / 69108321197)
theorem q11EdgeS004G034082P04LogK_exact : logRed q11EdgeS004G034082P04LogArgument = q11EdgeS004G034082P04LogK := by
  have hBridge1 : q11EdgeS004G034082P04LogArgument = N3.frac (143155549401323398837404707989600588478521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22030530208421654249993091230407078336119 : Int) * 143155549401323398837404707989600588478521 + (44559693412985551924212001115775087618658 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P04LogArgument.num = (143155549401323398837404707989600588478521 : Int) ∧ q11EdgeS004G034082P04LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (-22030530208421654249993091230407078336119) (44559693412985551924212001115775087618658) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 143155549401323398837404707989600588478521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (143155549401323398837404707989600588478521 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 143155549401323398837404707989600588478521 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143155549401323398837404707989600588478521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (143155549401323398837404707989600588478521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P04LogArgument / pow2z (1 : Int)) = N3.frac (143155549401323398837404707989600588478521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (141553606590568585234439121626976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141553606590568585234439121626976049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (143155549401323398837404707989600588478521 : Int) * 3 ≤ (4 : Int) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136747778158304144425542362539102434564437 rfl
  have hBridge42 : (q11EdgeS004G034082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (141553606590568585234439121626976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141553606590568585234439121626976049999999 rfl
  have hInt45 : (2 : Int) * 141553606590568585234439121626976050000000 ≤ (143155549401323398837404707989600588478521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146359435022833026043335880714849665435563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 143155549401323398837404707989600588478521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G034082P04LogDown_exact : rdn (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK) = q11EdgeS004G034082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogArgument = N3.frac (143155549401323398837404707989600588478521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143155549401323398837404707989600588478521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (143155549401323398837404707989600588478521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK) = N3.frac (143155549401323398837404707989600588478521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141553606590568585234439121626976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1111954650528 : Int) * 141553606590568585234439121626976050000000 ≤ (143155549401323398837404707989600588478521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22983769135581998116255062930281522999296 rfl
  have hInt18 : (143155549401323398837404707989600588478521 : Int) * 1099511627776 < ((1111954650528 : Int)+1) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118569837454986587118184058696694527000703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK)) = N3.frac (1111954650528) 1099511627776 := root129_rdn_cert (1111954650528 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P04LogDown = N3.frac (34748582829) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111954650528 : Int) * 34359738368 = (34748582829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK)) = q11EdgeS004G034082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P04LogUp_exact : rup (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK) = q11EdgeS004G034082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogArgument = N3.frac (143155549401323398837404707989600588478521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143155549401323398837404707989600588478521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (143155549401323398837404707989600588478521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK) = N3.frac (143155549401323398837404707989600588478521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141553606590568585234439121626976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1111954650529 : Int)-1) * 141553606590568585234439121626976050000000 < (143155549401323398837404707989600588478521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22983769135581998116255062930281522999295 rfl
  have hInt18 : (143155549401323398837404707989600588478521 : Int) * 1099511627776 ≤ (1111954650529 : Int) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118569837454986587118184058696694527000704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK)) = N3.frac (1111954650529) 1099511627776 := root129_rup_cert (1111954650529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P04LogUp = N3.frac (1111954650529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111954650529 : Int) * 1099511627776 = (1111954650529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P04LogArgument / pow2z q11EdgeS004G034082P04LogK)) = q11EdgeS004G034082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P04LogY_exact : logCoordinate q11EdgeS004G034082P04LogDown = q11EdgeS004G034082P04LogY := by
  have hBridge1 : q11EdgeS004G034082P04LogDown = N3.frac (34748582829) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((34748582829 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (388844461 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P04LogDown - (1 : Rat)) = N3.frac (388844461) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((34748582829 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (69108321197 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P04LogDown + (1 : Rat)) = N3.frac (69108321197) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (388844461 : Int) * 34359738368 * (69108321197 : Int) = (388844461 : Int) * 34359738368 * (69108321197 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P04LogDown - (1 : Rat)) / (q11EdgeS004G034082P04LogDown + (1 : Rat))) = N3.frac (388844461) (69108321197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P04LogDown = ((q11EdgeS004G034082P04LogDown - (1 : Rat)) / (q11EdgeS004G034082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P04LogDown = N3.frac (388844461) (69108321197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt23 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388844461 : Int) * 69108321197 = (388844461 : Int) * 69108321197 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P04LogDown = q11EdgeS004G034082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P04LogH0 : Rat := ((8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692 : Rat) / 8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785)
def q11EdgeS004G034082P04LogH1 : Rat := ((600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067 : Rat) / 1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865)
def q11EdgeS004G034082P04LogH2 : Rat := ((75496203721396919233559436422175749095523112432014671637350761880672 : Rat) / 377472482514667944306311092564186901424733644098107970679056913761985)
def q11EdgeS004G034082P04LogH3 : Rat := ((2258225258800066561699005068223628207991257055 : Rat) / 15807187576018631199809456286745512602343843333)
def q11EdgeS004G034082P04LogH4 : Rat := ((52536921445478568065588 : Rat) / 472820045808104231768091)
def q11EdgeS004G034082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P04LogP1 : Rat := ((151200014850380521 : Rat) / 4775960058667719512809)
def q11EdgeS004G034082P04LogP2 : Rat := ((22861444490755290084201618496231441 : Rat) / 22809794481989366810691856113629888315070481)
def q11EdgeS004G034082P04LogP3 : Rat := ((3456650746503349808166409160762359032308703334160761 : Rat) / 108938667392400561127362508676533016284194413881127841465817291129)
def q11EdgeS004G034082P04LogP4 : Rat := ((522645644203885404768215917550798013186370027530684715588719036936481 : Rat) / 520286724310592566598386189430740845784202758407472888356245543900863035541663997571361)
def q11EdgeS004G034082P04LogP5 : Rat := ((79024029165114167271830614219794841512291991191010128536928348555934160663396956686601 : Rat) / 2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049)
def q11EdgeS004G034082P04LogP6 : Rat := ((11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121 : Rat) / 11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641)
theorem q11EdgeS004G034082P04LogH6_exact : hsum (q11EdgeS004G034082P04LogY ^ 2) 6 0 = q11EdgeS004G034082P04LogH6 := by
  have hBridge1 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt2 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge6 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge8 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P04LogH5_exact : hsum (q11EdgeS004G034082P04LogY ^ 2) 5 1 = q11EdgeS004G034082P04LogH5 := by
  have hBridge1 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt2 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge6 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge8 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151200014850380521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4775960058667719512809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH6)) = q11EdgeS004G034082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 5 0 q11EdgeS004G034082P04LogH6 q11EdgeS004G034082P04LogH5 q11EdgeS004G034082P04LogH6_exact hBridge32
theorem q11EdgeS004G034082P04LogH4_exact : hsum (q11EdgeS004G034082P04LogY ^ 2) 4 2 = q11EdgeS004G034082P04LogH4 := by
  have hBridge1 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt2 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge6 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge8 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogH4 = N3.frac (52536921445478568065588) (472820045808104231768091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52535560645344914640899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151200014850380521 : Int) * (1 : Int) * (52535560645344914640899 : Int) = (151200014850380521 : Int) * 4775960058667719512809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH5) = N3.frac (151200014850380521) (52535560645344914640899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52535560645344914640899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472820045808104231768091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52535560645344914640899 + (151200014850380521 : Int) * 9) * (472820045808104231768091 : Int) = (52536921445478568065588 : Int) * 9 * 52535560645344914640899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH5)) = N3.frac (52536921445478568065588) (472820045808104231768091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472820045808104231768091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472820045808104231768091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52536921445478568065588 : Int) * 472820045808104231768091 = (52536921445478568065588 : Int) * 472820045808104231768091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH5)) = q11EdgeS004G034082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 4 1 q11EdgeS004G034082P04LogH5 q11EdgeS004G034082P04LogH4 q11EdgeS004G034082P04LogH5_exact hBridge32
theorem q11EdgeS004G034082P04LogH3_exact : hsum (q11EdgeS004G034082P04LogY ^ 2) 3 3 = q11EdgeS004G034082P04LogH3 := by
  have hBridge1 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt2 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge6 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge8 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogH3 = N3.frac (2258225258800066561699005068223628207991257055) (15807187576018631199809456286745512602343843333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P04LogH4 = N3.frac (52536921445478568065588) (472820045808104231768091) := rfl
  have hInt19 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472820045808104231768091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2258169653716947314258493755249358943191977619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151200014850380521 : Int) * (52536921445478568065588 : Int) * (2258169653716947314258493755249358943191977619 : Int) = (7943583302749634358758996324180685611348 : Int) * 4775960058667719512809 * 472820045808104231768091 := rfl
  have hBridge23 : ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH4) = N3.frac (7943583302749634358758996324180685611348) (2258169653716947314258493755249358943191977619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2258169653716947314258493755249358943191977619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15807187576018631199809456286745512602343843333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2258169653716947314258493755249358943191977619 + (7943583302749634358758996324180685611348 : Int) * 7) * (15807187576018631199809456286745512602343843333 : Int) = (2258225258800066561699005068223628207991257055 : Int) * 7 * 2258169653716947314258493755249358943191977619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH4)) = N3.frac (2258225258800066561699005068223628207991257055) (15807187576018631199809456286745512602343843333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15807187576018631199809456286745512602343843333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15807187576018631199809456286745512602343843333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2258225258800066561699005068223628207991257055 : Int) * 15807187576018631199809456286745512602343843333 = (2258225258800066561699005068223628207991257055 : Int) * 15807187576018631199809456286745512602343843333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH4)) = q11EdgeS004G034082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 3 2 q11EdgeS004G034082P04LogH4 q11EdgeS004G034082P04LogH3 q11EdgeS004G034082P04LogH4_exact hBridge32
theorem q11EdgeS004G034082P04LogH2_exact : hsum (q11EdgeS004G034082P04LogY ^ 2) 2 4 = q11EdgeS004G034082P04LogH2 := by
  have hBridge1 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt2 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge6 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge8 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogH2 = N3.frac (75496203721396919233559436422175749095523112432014671637350761880672) (377472482514667944306311092564186901424733644098107970679056913761985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P04LogH3 = N3.frac (2258225258800066561699005068223628207991257055) (15807187576018631199809456286745512602343843333) := rfl
  have hInt19 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15807187576018631199809456286745512602343843333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75494496502933588861262218512837380284946728819621594135811382752397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151200014850380521 : Int) * (2258225258800066561699005068223628207991257055 : Int) * (75494496502933588861262218512837380284946728819621594135811382752397 : Int) = (341443692666074459443581867673762115276722478615500307875825655 : Int) * 4775960058667719512809 * 15807187576018631199809456286745512602343843333 := rfl
  have hBridge23 : ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH3) = N3.frac (341443692666074459443581867673762115276722478615500307875825655) (75494496502933588861262218512837380284946728819621594135811382752397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75494496502933588861262218512837380284946728819621594135811382752397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377472482514667944306311092564186901424733644098107970679056913761985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75494496502933588861262218512837380284946728819621594135811382752397 + (341443692666074459443581867673762115276722478615500307875825655 : Int) * 5) * (377472482514667944306311092564186901424733644098107970679056913761985 : Int) = (75496203721396919233559436422175749095523112432014671637350761880672 : Int) * 5 * 75494496502933588861262218512837380284946728819621594135811382752397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH3)) = N3.frac (75496203721396919233559436422175749095523112432014671637350761880672) (377472482514667944306311092564186901424733644098107970679056913761985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377472482514667944306311092564186901424733644098107970679056913761985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377472482514667944306311092564186901424733644098107970679056913761985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75496203721396919233559436422175749095523112432014671637350761880672 : Int) * 377472482514667944306311092564186901424733644098107970679056913761985 = (75496203721396919233559436422175749095523112432014671637350761880672 : Int) * 377472482514667944306311092564186901424733644098107970679056913761985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH3)) = q11EdgeS004G034082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 2 3 q11EdgeS004G034082P04LogH3 q11EdgeS004G034082P04LogH2 q11EdgeS004G034082P04LogH3_exact hBridge32
theorem q11EdgeS004G034082P04LogH1_exact : hsum (q11EdgeS004G034082P04LogY ^ 2) 1 5 = q11EdgeS004G034082P04LogH1 := by
  have hBridge1 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt2 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge6 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge8 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogH1 = N3.frac (600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067) (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P04LogH2 = N3.frac (75496203721396919233559436422175749095523112432014671637350761880672) (377472482514667944306311092564186901424733644098107970679056913761985) := rfl
  have hInt19 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377472482514667944306311092564186901424733644098107970679056913761985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151200014850380521 : Int) * (75496203721396919233559436422175749095523112432014671637350761880672 : Int) * (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) = (11415027123822567341794707082494277402859771406460415517251051665882536677240795190112 : Int) * 4775960058667719512809 * 377472482514667944306311092564186901424733644098107970679056913761985 := rfl
  have hBridge23 : ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH2) = N3.frac (11415027123822567341794707082494277402859771406460415517251051665882536677240795190112) (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 + (11415027123822567341794707082494277402859771406460415517251051665882536677240795190112 : Int) * 3) * (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) = (600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067 : Int) * 3 * 1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH2)) = N3.frac (600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067) (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067 : Int) * 1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 = (600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067 : Int) * 1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH2)) = q11EdgeS004G034082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 1 4 q11EdgeS004G034082P04LogH2 q11EdgeS004G034082P04LogH1 q11EdgeS004G034082P04LogH2_exact hBridge32
theorem q11EdgeS004G034082P04LogH0_exact : hsum (q11EdgeS004G034082P04LogY ^ 2) 0 6 = q11EdgeS004G034082P04LogH0 := by
  have hBridge1 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt2 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge6 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge8 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P04LogH0 = N3.frac (8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692) (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P04LogH1 = N3.frac (600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067) (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865) := rfl
  have hInt19 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151200014850380521 : Int) * (600942581605858236988477843499588171158157045732037646466980854257162688587299157990112067 : Int) * (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) = (90862527263031773551747911998230800025483993803793494343765555895619946254908348012921368346461750383846907 : Int) * 4775960058667719512809 * 1802793499736203243263408146377517030642262557881893558154390809616490418151865751584765865 := rfl
  have hBridge23 : ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH1) = N3.frac (90862527263031773551747911998230800025483993803793494343765555895619946254908348012921368346461750383846907) (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 + (90862527263031773551747911998230800025483993803793494343765555895619946254908348012921368346461750383846907 : Int) * 1) * (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) = (8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692 : Int) * 1 * 8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH1)) = N3.frac (8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692) (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692 : Int) * 8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 = (8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692 : Int) * 8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P04LogY ^ 2) * q11EdgeS004G034082P04LogH1)) = q11EdgeS004G034082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 0 5 q11EdgeS004G034082P04LogH1 q11EdgeS004G034082P04LogH0 q11EdgeS004G034082P04LogH1_exact hBridge32
theorem q11EdgeS004G034082P04LogP0_exact : (q11EdgeS004G034082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P04LogP0 := by
  have hBridge1 : q11EdgeS004G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P04LogP1_exact : (q11EdgeS004G034082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P04LogP1 := by
  have hBridge1 : q11EdgeS004G034082P04LogP1 = N3.frac (151200014850380521) (4775960058667719512809) := rfl
  have hBridge2 : q11EdgeS004G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt4 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge8 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge10 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (151200014850380521 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 1 * 4775960058667719512809 := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogP0 * (q11EdgeS004G034082P04LogY ^ 2)) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151200014850380521 : Int) * 4775960058667719512809 = (151200014850380521 : Int) * 4775960058667719512809 := rfl
  have hBridge19 : (q11EdgeS004G034082P04LogP0 * (q11EdgeS004G034082P04LogY ^ 2)) = q11EdgeS004G034082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 0 q11EdgeS004G034082P04LogP0 q11EdgeS004G034082P04LogP1 q11EdgeS004G034082P04LogP0_exact hBridge19
theorem q11EdgeS004G034082P04LogP2_exact : (q11EdgeS004G034082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P04LogP2 := by
  have hBridge1 : q11EdgeS004G034082P04LogP2 = N3.frac (22861444490755290084201618496231441) (22809794481989366810691856113629888315070481) := rfl
  have hBridge2 : q11EdgeS004G034082P04LogP1 = N3.frac (151200014850380521) (4775960058667719512809) := rfl
  have hBridge3 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt4 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge8 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge10 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge9.trans hBridge8
  have hInt11 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22809794481989366810691856113629888315070481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151200014850380521 : Int) * (151200014850380521 : Int) * (22809794481989366810691856113629888315070481 : Int) = (22861444490755290084201618496231441 : Int) * 4775960058667719512809 * 4775960058667719512809 := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogP1 * (q11EdgeS004G034082P04LogY ^ 2)) = N3.frac (22861444490755290084201618496231441) (22809794481989366810691856113629888315070481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22809794481989366810691856113629888315070481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22809794481989366810691856113629888315070481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22861444490755290084201618496231441 : Int) * 22809794481989366810691856113629888315070481 = (22861444490755290084201618496231441 : Int) * 22809794481989366810691856113629888315070481 := rfl
  have hBridge19 : (q11EdgeS004G034082P04LogP1 * (q11EdgeS004G034082P04LogY ^ 2)) = q11EdgeS004G034082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 1 q11EdgeS004G034082P04LogP1 q11EdgeS004G034082P04LogP2 q11EdgeS004G034082P04LogP1_exact hBridge19
theorem q11EdgeS004G034082P04LogP3_exact : (q11EdgeS004G034082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P04LogP3 := by
  have hBridge1 : q11EdgeS004G034082P04LogP3 = N3.frac (3456650746503349808166409160762359032308703334160761) (108938667392400561127362508676533016284194413881127841465817291129) := rfl
  have hBridge2 : q11EdgeS004G034082P04LogP2 = N3.frac (22861444490755290084201618496231441) (22809794481989366810691856113629888315070481) := rfl
  have hBridge3 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt4 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge8 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge10 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge9.trans hBridge8
  have hInt11 : (22809794481989366810691856113629888315070481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108938667392400561127362508676533016284194413881127841465817291129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22861444490755290084201618496231441 : Int) * (151200014850380521 : Int) * (108938667392400561127362508676533016284194413881127841465817291129 : Int) = (3456650746503349808166409160762359032308703334160761 : Int) * 22809794481989366810691856113629888315070481 * 4775960058667719512809 := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogP2 * (q11EdgeS004G034082P04LogY ^ 2)) = N3.frac (3456650746503349808166409160762359032308703334160761) (108938667392400561127362508676533016284194413881127841465817291129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108938667392400561127362508676533016284194413881127841465817291129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108938667392400561127362508676533016284194413881127841465817291129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3456650746503349808166409160762359032308703334160761 : Int) * 108938667392400561127362508676533016284194413881127841465817291129 = (3456650746503349808166409160762359032308703334160761 : Int) * 108938667392400561127362508676533016284194413881127841465817291129 := rfl
  have hBridge19 : (q11EdgeS004G034082P04LogP2 * (q11EdgeS004G034082P04LogY ^ 2)) = q11EdgeS004G034082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 2 q11EdgeS004G034082P04LogP2 q11EdgeS004G034082P04LogP3 q11EdgeS004G034082P04LogP2_exact hBridge19
theorem q11EdgeS004G034082P04LogP4_exact : (q11EdgeS004G034082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P04LogP4 := by
  have hBridge1 : q11EdgeS004G034082P04LogP4 = N3.frac (522645644203885404768215917550798013186370027530684715588719036936481) (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361) := rfl
  have hBridge2 : q11EdgeS004G034082P04LogP3 = N3.frac (3456650746503349808166409160762359032308703334160761) (108938667392400561127362508676533016284194413881127841465817291129) := rfl
  have hBridge3 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt4 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge8 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge10 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge9.trans hBridge8
  have hInt11 : (108938667392400561127362508676533016284194413881127841465817291129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3456650746503349808166409160762359032308703334160761 : Int) * (151200014850380521 : Int) * (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 : Int) = (522645644203885404768215917550798013186370027530684715588719036936481 : Int) * 108938667392400561127362508676533016284194413881127841465817291129 * 4775960058667719512809 := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogP3 * (q11EdgeS004G034082P04LogY ^ 2)) = N3.frac (522645644203885404768215917550798013186370027530684715588719036936481) (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522645644203885404768215917550798013186370027530684715588719036936481 : Int) * 520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 = (522645644203885404768215917550798013186370027530684715588719036936481 : Int) * 520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 := rfl
  have hBridge19 : (q11EdgeS004G034082P04LogP3 * (q11EdgeS004G034082P04LogY ^ 2)) = q11EdgeS004G034082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 3 q11EdgeS004G034082P04LogP3 q11EdgeS004G034082P04LogP4 q11EdgeS004G034082P04LogP3_exact hBridge19
theorem q11EdgeS004G034082P04LogP5_exact : (q11EdgeS004G034082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P04LogP5 := by
  have hBridge1 : q11EdgeS004G034082P04LogP5 = N3.frac (79024029165114167271830614219794841512291991191010128536928348555934160663396956686601) (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049) := rfl
  have hBridge2 : q11EdgeS004G034082P04LogP4 = N3.frac (522645644203885404768215917550798013186370027530684715588719036936481) (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361) := rfl
  have hBridge3 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt4 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge8 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge10 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge9.trans hBridge8
  have hInt11 : (520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (522645644203885404768215917550798013186370027530684715588719036936481 : Int) * (151200014850380521 : Int) * (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 : Int) = (79024029165114167271830614219794841512291991191010128536928348555934160663396956686601 : Int) * 520286724310592566598386189430740845784202758407472888356245543900863035541663997571361 * 4775960058667719512809 := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogP4 * (q11EdgeS004G034082P04LogY ^ 2)) = N3.frac (79024029165114167271830614219794841512291991191010128536928348555934160663396956686601) (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79024029165114167271830614219794841512291991191010128536928348555934160663396956686601 : Int) * 2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 = (79024029165114167271830614219794841512291991191010128536928348555934160663396956686601 : Int) * 2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 := rfl
  have hBridge19 : (q11EdgeS004G034082P04LogP4 * (q11EdgeS004G034082P04LogY ^ 2)) = q11EdgeS004G034082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 4 q11EdgeS004G034082P04LogP4 q11EdgeS004G034082P04LogP5 q11EdgeS004G034082P04LogP4_exact hBridge19
theorem q11EdgeS004G034082P04LogP6_exact : (q11EdgeS004G034082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P04LogP6 := by
  have hBridge1 : q11EdgeS004G034082P04LogP6 = N3.frac (11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121) (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641) := rfl
  have hBridge2 : q11EdgeS004G034082P04LogP5 = N3.frac (79024029165114167271830614219794841512291991191010128536928348555934160663396956686601) (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049) := rfl
  have hBridge3 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hInt4 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge8 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge10 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge9.trans hBridge8
  have hInt11 : (2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79024029165114167271830614219794841512291991191010128536928348555934160663396956686601 : Int) * (151200014850380521 : Int) * (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 : Int) = (11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121 : Int) * 2484868614362453282463256732947211349586818324122478670899633718229115692881483134743945876578462526131063049 * 4775960058667719512809 := rfl
  have hBridge15 : (q11EdgeS004G034082P04LogP5 * (q11EdgeS004G034082P04LogY ^ 2)) = N3.frac (11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121) (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121 : Int) * 11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 = (11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121 : Int) * 11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 := rfl
  have hBridge19 : (q11EdgeS004G034082P04LogP5 * (q11EdgeS004G034082P04LogY ^ 2)) = q11EdgeS004G034082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04LogY ^ 2) 5 q11EdgeS004G034082P04LogP5 q11EdgeS004G034082P04LogP6 q11EdgeS004G034082P04LogP5_exact hBridge19
def q11EdgeS004G034082P04LogPositive : QI := ⟨((387248263137 : Rat) / 549755813888), ((193624131569 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082P04LogPositive_exact : logPos q11EdgeS004G034082P04LogArgument q11EdgeS004G034082P04LogK = q11EdgeS004G034082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P04LogArgument q11EdgeS004G034082P04LogK q11EdgeS004G034082P04LogDown q11EdgeS004G034082P04LogUp q11EdgeS004G034082P04LogY q11EdgeS004G034082P04LogH0 q11EdgeS004G034082P04LogP6 q11EdgeS004G034082P04LogPositive
    q11EdgeS004G034082P04LogDown_exact q11EdgeS004G034082P04LogUp_exact q11EdgeS004G034082P04LogY_exact q11EdgeS004G034082P04LogH0_exact q11EdgeS004G034082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P04LogDown = N3.frac (34748582829) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G034082P04LogUp = N3.frac (1111954650529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P04LogY = N3.frac (388844461) (69108321197) := rfl
  have hBridge7 : q11EdgeS004G034082P04LogH0 = N3.frac (8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692) (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785) := rfl
  have hBridge8 : q11EdgeS004G034082P04LogP6 = N3.frac (11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121) (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (34748582829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34748582828 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (69108321197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69108321196 rfl
  have hInt15 : (0 : Int) * 69108321197 ≤ (388844461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388844461 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (388844461 : Int) * (8610160611293163655508736327574085557118350977078192388161574599219781495780593970235785383712719114794517311692 : Int) * (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 : Int) = (3348013262021720734611084258086664736025569898890793074028990255944906956264578836616184010441450443036671209820044738012 : Int) * 69108321197 * 8610069748765900623735184579662087326318325493084388594667230833663885875834339061887772462344372653044133464785 := rfl
  have hBridge21 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0) = N3.frac (3348013262021720734611084258086664736025569898890793074028990255944906956264578836616184010441450443036671209820044738012) (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3348013262021720734611084258086664736025569898890793074028990255944906956264578836616184010441450443036671209820044738012 : Int) * (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 : Int) = (6696026524043441469222168516173329472051139797781586148057980511889813912529157673232368020882900886073342419640089476024 : Int) * 1 * 595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) = N3.frac (6696026524043441469222168516173329472051139797781586148057980511889813912529157673232368020882900886073342419640089476024) (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (820152210712560434532281489516498783602398915932660533909130784747407763595195459766230503121116409686403429592093593047497968363092400405277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (388844461 : Int) * (11948434383302165496048111264762045457765476078503899482063969440164221660048758325208674469380192099121 : Int) * (820152210712560434532281489516498783602398915932660533909130784747407763595195459766230503121116409686403429592093593047497968363092400405277 : Int) = (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781 : Int) * 69108321197 * 11867633253232077272511978215063842677277920100372721747005032875670880313935452692027437951961112369522973836914193692759542094641 := rfl
  have hBridge31 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) = N3.frac (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781) (820152210712560434532281489516498783602398915932660533909130784747407763595195459766230503121116409686403429592093593047497968363092400405277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (69108321197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (388844461 : Int) * (388844461 : Int) * (4775960058667719512809 : Int) = (151200014850380521 : Int) * 69108321197 * 69108321197 := rfl
  have hBridge36 : (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) = N3.frac (151200014850380521) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082P04LogY ^ 2) = (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogY) := pow_two q11EdgeS004G034082P04LogY
  have hBridge38 : (q11EdgeS004G034082P04LogY ^ 2) = N3.frac (151200014850380521) (4775960058667719512809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4775960058667719512809 - (151200014850380521 : Int) * 1) * (4775960058667719512809 : Int) = (4775808858652869132288 : Int) * 1 * 4775960058667719512809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2)) = N3.frac (4775808858652869132288) (4775960058667719512809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (820152210712560434532281489516498783602398915932660533909130784747407763595195459766230503121116409686403429592093593047497968363092400405277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4775960058667719512809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (820126245875142195318998038646532538558569612281210803996657295482851608594819572162276500213877508251892414226413857841991520303917054296064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4775808858652869132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781 : Int) * 4775960058667719512809 * (820126245875142195318998038646532538558569612281210803996657295482851608594819572162276500213877508251892414226413857841991520303917054296064 : Int) = (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781 : Int) * 820152210712560434532281489516498783602398915932660533909130784747407763595195459766230503121116409686403429592093593047497968363092400405277 * (4775808858652869132288 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))) = N3.frac (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781) (820126245875142195318998038646532538558569612281210803996657295482851608594819572162276500213877508251892414226413857841991520303917054296064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (820126245875142195318998038646532538558569612281210803996657295482851608594819572162276500213877508251892414226413857841991520303917054296064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781 : Int) * (410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 : Int) = (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781 : Int) * 1 * 820126245875142195318998038646532538558569612281210803996657295482851608594819572162276500213877508251892414226413857841991520303917054296064 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2)))) = N3.frac (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781) (410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G034082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G034082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1111954650529 : Int) * 34359738368 - (34748582829 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS004G034082P04LogUp - q11EdgeS004G034082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1111954650528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34748582829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1111954650528 : Int) = (1 : Int) * 1099511627776 * (34748582829 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082P04LogUp - q11EdgeS004G034082P04LogDown) / q11EdgeS004G034082P04LogDown) = N3.frac (1) (1111954650528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6696026524043441469222168516173329472051139797781586148057980511889813912529157673232368020882900886073342419640089476024 : Int) * 410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 - (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781 : Int) * 595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645) * (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) = (5329823798550207795340906856423390709561489206788878043443413259545873333695100814227700778702836587138859534044007637685342487684744032685097 : Int) * 595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 * 410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) = N3.frac (5329823798550207795340906856423390709561489206788878043443413259545873333695100814227700778702836587138859534044007637685342487684744032685097) (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5329823798550207795340906856423390709561489206788878043443413259545873333695100814227700778702836587138859534044007637685342487684744032685097 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960) * (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 : Int) = (31816502230575591789382126392512949041037428653421907451924297021363669054011144062884996816821365824570568595125290200726375777889941433988140824976912554457 : Int) * 473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) + ((q11EdgeS004G034082P04LogK : Rat) * L2.lo)) = N3.frac (31816502230575591789382126392512949041037428653421907451924297021363669054011144062884996816821365824570568595125290200726375777889941433988140824976912554457) (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6696026524043441469222168516173329472051139797781586148057980511889813912529157673232368020882900886073342419640089476024 : Int) * 410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 + (4646082527568997942443625454814425859282314810154242480501343364481128522886184664685029736570601800859163818781 : Int) * 595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645) * (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) = (5329823798550207795340906867155841348245874453833652844064736994488020545151400944185803950654243475005946109466426329163432647669412454069207 : Int) * 595027465726286954666073777801368964670669789643269329226626429783385905446311164251143840494546492932037015300898268547645 * 410063122937571097659499019323266269279284806140605401998328647741425804297409786081138250106938754125946207113206928920995760151958527148032 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) = N3.frac (5329823798550207795340906867155841348245874453833652844064736994488020545151400944185803950654243475005946109466426329163432647669412454069207) (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1111954650528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5329823798550207795340906867155841348245874453833652844064736994488020545151400944185803950654243475005946109466426329163432647669412454069207 : Int) * 1111954650528 + (1 : Int) * 473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960) * (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) = (5329823798976145046260267426789544927642549535048637203553577207079390126539548082192346406370634662591932385048858684393234258141939236205527 : Int) * 473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 * 1111954650528 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) + ((q11EdgeS004G034082P04LogUp - q11EdgeS004G034082P04LogDown) / q11EdgeS004G034082P04LogDown)) = N3.frac (5329823798976145046260267426789544927642549535048637203553577207079390126539548082192346406370634662591932385048858684393234258141939236205527) (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5329823798976145046260267426789544927642549535048637203553577207079390126539548082192346406370634662591932385048858684393234258141939236205527 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960) * (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 : Int) = (31816502230616212331087542449847758233301773984192221830770249808631918187326470453733728089674388054564082420530255153931804820674913549163786663044492977703 : Int) * 473622906992894617796721367318372541017573951092399239308069588141346803963508302923714678873514261015467869215754002903750102975512098855976960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) + ((q11EdgeS004G034082P04LogUp - q11EdgeS004G034082P04LogDown) / q11EdgeS004G034082P04LogDown)) + ((q11EdgeS004G034082P04LogK : Rat) * L2.hi)) = N3.frac (31816502230616212331087542449847758233301773984192221830770249808631918187326470453733728089674388054564082420530255153931804820674913549163786663044492977703) (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (774496526274 : Int) * 45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 ≤ (31816502230575591789382126392512949041037428653421907451924297021363669054011144062884996816821365824570568595125290200726375777889941433988140824976912554457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22170799880395090614303106213323115343385622329913778449964625246250000167933343470568353584071571932993992561120378033527549530389942046284640369826313797632 rfl
  have hInt114 : (31816502230575591789382126392512949041037428653421907451924297021363669054011144062884996816821365824570568595125290200726375777889941433988140824976912554457 : Int) * 1099511627776 < ((774496526274 : Int)+1) * 45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22997400325683879131020205336662058932734940327671293047768451625750389309177357415558610877590173235259702852064169667712046166585012449715359630173686202367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) + ((q11EdgeS004G034082P04LogK : Rat) * L2.lo))) = N3.frac (774496526274) 1099511627776 := root129_rdn_cert (774496526274 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((774496526276 : Int)-1) * 45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 < (31816502230616212331087542449847758233301773984192221830770249808631918187326470453733728089674388054564082420530255153931804820674913549163786663044492977703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21665357605981025144503993876276022989518562336500596431188401307285362181642354583464260823691662857713975239068786085258192540959095116049697826826803478527 rfl
  have hInt118 : (31816502230616212331087542449847758233301773984192221830770249808631918187326470453733728089674388054564082420530255153931804820674913549163786663044492977703 : Int) * 1099511627776 ≤ (774496526276 : Int) * 45168200206078969745323311549985174276120562657585071497733076872000389477110700886126964461661745168253695413184547701239595696974954496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23502842600097944600819317673709151286602000321084475066544675564715027295468346302662703637970082310539720174115761615981403156015859379950302173173196521472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) + ((q11EdgeS004G034082P04LogUp - q11EdgeS004G034082P04LogDown) / q11EdgeS004G034082P04LogDown)) + ((q11EdgeS004G034082P04LogK : Rat) * L2.hi))) = N3.frac (774496526276) 1099511627776 := root129_rup_cert (774496526276 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082P04LogPositive.lo = N3.frac (387248263137) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G034082P04LogPositive.hi = N3.frac (193624131569) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (774496526274 : Int) * 549755813888 = (387248263137 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) + ((q11EdgeS004G034082P04LogK : Rat) * L2.lo))) = q11EdgeS004G034082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (774496526276 : Int) * 274877906944 = (193624131569 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P04LogY * q11EdgeS004G034082P04LogP6) / ((1 : Rat) - (q11EdgeS004G034082P04LogY ^ 2))))) + ((q11EdgeS004G034082P04LogUp - q11EdgeS004G034082P04LogDown) / q11EdgeS004G034082P04LogDown)) + ((q11EdgeS004G034082P04LogK : Rat) * L2.hi))) = q11EdgeS004G034082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082P04LogValue : QI := ⟨((387248263137 : Rat) / 549755813888), ((193624131569 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082P04LogValue_exact : logI q11EdgeS004G034082P04LogArgument = q11EdgeS004G034082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P04LogArgument q11EdgeS004G034082P04LogK q11EdgeS004G034082P04LogPositive q11EdgeS004G034082P04LogValue q11EdgeS004G034082P04LogK_exact q11EdgeS004G034082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P04LogArgument = N3.frac (143155549401323398837404707989600588478521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (143155549401323398837404707989600588478521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143155549401323398837404707989600588478520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P04LogPositive.lo = N3.frac (387248263137) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G034082P04LogPositive.hi = N3.frac (193624131569) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G034082P04LogValue.lo = N3.frac (387248263137) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G034082P04LogValue.hi = N3.frac (193624131569) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (387248263137 : Int) * 549755813888 = (387248263137 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G034082P04LogPositive.lo = q11EdgeS004G034082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (193624131569 : Int) * 274877906944 = (193624131569 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G034082P04LogPositive.hi = q11EdgeS004G034082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P04AtanMagnitude : Rat := ((271831601221606746539 : Rat) / 263178893490000000000)
def q11EdgeS004G034082P04AtanReduced : Rat := ((263178893490000000000 : Rat) / 271831601221606746539)
def q11EdgeS004G034082P04AtanRatio : Rat := ((237220770295179760383 : Rat) / 1876863085356426986156)
def q11EdgeS004G034082P04AtanDown : Rat := ((4342801383 : Rat) / 34359738368)
def q11EdgeS004G034082P04AtanUp : Rat := ((138969644257 : Rat) / 1099511627776)
def q11EdgeS004G034082P04AtanIndex : Nat := 3
theorem q11EdgeS004G034082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P04AtanArgument = q11EdgeS004G034082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P04AtanArgument = N3.frac (271831601221606746539) (263178893490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (0 : Int) * 263178893490000000000 ≤ (271831601221606746539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271831601221606746539 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P04AtanMagnitude = N3.frac (271831601221606746539) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (271831601221606746539 : Int) * 263178893490000000000 = (271831601221606746539 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P04AtanArgument = q11EdgeS004G034082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P04AtanMagnitude = q11EdgeS004G034082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P04AtanMagnitude = N3.frac (271831601221606746539) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (1 : Int) * 263178893490000000000 < (271831601221606746539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8652707731606746538 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263178893490000000000 * (271831601221606746539 : Int) = (263178893490000000000 : Int) * 1 * (271831601221606746539 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082P04AtanMagnitude) = N3.frac (263178893490000000000) (271831601221606746539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082P04AtanReduced = N3.frac (263178893490000000000) (271831601221606746539) := rfl
  have hInt14 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263178893490000000000 : Int) * 271831601221606746539 = (263178893490000000000 : Int) * 271831601221606746539 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082P04AtanMagnitude) = q11EdgeS004G034082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082P04AtanIndex_exact : atIdx q11EdgeS004G034082P04AtanReduced = q11EdgeS004G034082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P04AtanReduced = N3.frac (263178893490000000000) (271831601221606746539) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (271831601221606746539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271831601221606746538 rfl
  have hInt12 : (1 : Int) * 271831601221606746539 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1833599546698393253461 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (271831601221606746539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271831601221606746538 rfl
  have hInt24 : (3 : Int) * 271831601221606746539 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1289936344255179760383 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (271831601221606746539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271831601221606746538 rfl
  have hInt36 : (5 : Int) * 271831601221606746539 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746273141811966267305 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P04AtanIndex]
theorem q11EdgeS004G034082P04AtanRatio_exact : (q11EdgeS004G034082P04AtanReduced - (q11EdgeS004G034082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P04AtanReduced * ((q11EdgeS004G034082P04AtanIndex : Rat) / 4)) = q11EdgeS004G034082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P04AtanReduced = N3.frac (263178893490000000000) (271831601221606746539) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1087326404886426986156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263178893490000000000 : Int) * 4 - (3 : Int) * 271831601221606746539) * (1087326404886426986156 : Int) = (237220770295179760383 : Int) * 271831601221606746539 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P04AtanReduced - ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (237220770295179760383) (1087326404886426986156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263178893490000000000 : Int) * (3 : Int) * (271831601221606746539 : Int) = (197384170117500000000 : Int) * 271831601221606746539 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P04AtanReduced * ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (197384170117500000000) (271831601221606746539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 271831601221606746539 + (197384170117500000000 : Int) * 1) * (271831601221606746539 : Int) = (469215771339106746539 : Int) * 1 * 271831601221606746539 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P04AtanReduced * ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (469215771339106746539) (271831601221606746539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1087326404886426986156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (271831601221606746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1876863085356426986156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (469215771339106746539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (237220770295179760383 : Int) * 271831601221606746539 * (1876863085356426986156 : Int) = (237220770295179760383 : Int) * 1087326404886426986156 * (469215771339106746539 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P04AtanReduced - ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P04AtanReduced * ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (237220770295179760383) (1876863085356426986156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P04AtanRatio = N3.frac (237220770295179760383) (1876863085356426986156) := rfl
  have hInt35 : (1876863085356426986156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1876863085356426986156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (237220770295179760383 : Int) * 1876863085356426986156 = (237220770295179760383 : Int) * 1876863085356426986156 := rfl
  have hBridge38 : ((q11EdgeS004G034082P04AtanReduced - ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P04AtanReduced * ((q11EdgeS004G034082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P04AtanDown_exact : rdn q11EdgeS004G034082P04AtanRatio = q11EdgeS004G034082P04AtanDown := by
  have hBridge1 : q11EdgeS004G034082P04AtanRatio = N3.frac (237220770295179760383) (1876863085356426986156) := rfl
  have hInt2 : 0 < (1876863085356426986156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (138969644256 : Int) * 1876863085356426986156 ≤ (237220770295179760383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328465115904410278272 rfl
  have hInt4 : (237220770295179760383 : Int) * 1099511627776 < ((138969644256 : Int)+1) * 1876863085356426986156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1548397969452016707883 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P04AtanRatio) = N3.frac (138969644256) 1099511627776 := root129_rdn_cert (138969644256 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138969644256 : Int) * 34359738368 = (4342801383 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P04AtanRatio) = q11EdgeS004G034082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P04AtanUp_exact : rup q11EdgeS004G034082P04AtanRatio = q11EdgeS004G034082P04AtanUp := by
  have hBridge1 : q11EdgeS004G034082P04AtanRatio = N3.frac (237220770295179760383) (1876863085356426986156) := rfl
  have hInt2 : 0 < (1876863085356426986156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((138969644257 : Int)-1) * 1876863085356426986156 < (237220770295179760383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328465115904410278271 rfl
  have hInt4 : (237220770295179760383 : Int) * 1099511627776 ≤ (138969644257 : Int) * 1876863085356426986156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1548397969452016707884 rfl
  have hBridge5 : (rup q11EdgeS004G034082P04AtanRatio) = N3.frac (138969644257) 1099511627776 := root129_rup_cert (138969644257 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P04AtanUp = N3.frac (138969644257) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138969644257 : Int) * 1099511627776 = (138969644257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P04AtanRatio) = q11EdgeS004G034082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P04AtanH0 : Rat := ((878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893 : Rat) / (385 * 2 ^ 350))
def q11EdgeS004G034082P04AtanH1 : Rat := ((740839447330111280432458749640163902597119700156174161485581982348885416935275267798569 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS004G034082P04AtanH2 : Rat := ((125275800551948063202445899350217316110240139327006446526652980973 : Rat) / (385 * 2 ^ 210))
def q11EdgeS004G034082P04AtanH3 : Rat := ((15143755329841661410444634429034220912199975 : Rat) / (77 * 2 ^ 140))
def q11EdgeS004G034082P04AtanH4 : Rat := ((12816768513221843923463 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G034082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P04AtanP1 : Rat := ((18859923852186712689 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G034082P04AtanP2 : Rat := ((355696727710281292097519177684233610721 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G034082P04AtanP3 : Rat := ((6708413199087896578958668482228225855071562867653897138769 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G034082P04AtanP4 : Rat := ((126520162103801991201336586547748028723883644455682989718676227274296966139841 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G034082P04AtanP5 : Rat := ((2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G034082P04AtanP6 : Rat := ((45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G034082P04AtanH6_exact : hsum (-q11EdgeS004G034082P04AtanDown ^ 2) 6 0 = q11EdgeS004G034082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge8 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (-18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P04AtanH5_exact : hsum (-q11EdgeS004G034082P04AtanDown ^ 2) 5 1 = q11EdgeS004G034082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge8 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (-18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18859923852186712689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH6)) = q11EdgeS004G034082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P04AtanDown ^ 2) 5 0 q11EdgeS004G034082P04AtanH6 q11EdgeS004G034082P04AtanH5 q11EdgeS004G034082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b29d36d3eb587979 : q11EdgeS004G034082P04AtanH4 = N3.frac (12816768513221843923463) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanH4_exact : hsum (-q11EdgeS004G034082P04AtanDown ^ 2) 4 2 = q11EdgeS004G034082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge8 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (-18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P04AtanH4 = N3.frac (12816768513221843923463) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b29d36d3eb587979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18859923852186712689 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-18859923852186712689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH5) = N3.frac (-18859923852186712689) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-18859923852186712689 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12816768513221843923463 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH5)) = N3.frac (12816768513221843923463) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12816768513221843923463 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12816768513221843923463 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH5)) = q11EdgeS004G034082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P04AtanDown ^ 2) 4 1 q11EdgeS004G034082P04AtanH5 q11EdgeS004G034082P04AtanH4 q11EdgeS004G034082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc203f95afef9c96 : q11EdgeS004G034082P04AtanH3 = N3.frac (15143755329841661410444634429034220912199975) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanH3_exact : hsum (-q11EdgeS004G034082P04AtanDown ^ 2) 3 3 = q11EdgeS004G034082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge8 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (-18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P04AtanH3 = N3.frac (15143755329841661410444634429034220912199975) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_cc203f95afef9c96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P04AtanH4 = N3.frac (12816768513221843923463) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b29d36d3eb587979
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18859923852186712689 : Int) * (12816768513221843923463 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-26858142021163142765881697630218231880223 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH4) = N3.frac (-26858142021163142765881697630218231880223) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-26858142021163142765881697630218231880223 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15143755329841661410444634429034220912199975 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH4)) = N3.frac (15143755329841661410444634429034220912199975) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15143755329841661410444634429034220912199975 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15143755329841661410444634429034220912199975 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH4)) = q11EdgeS004G034082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P04AtanDown ^ 2) 3 2 q11EdgeS004G034082P04AtanH4 q11EdgeS004G034082P04AtanH3 q11EdgeS004G034082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_611c368145c04944 : q11EdgeS004G034082P04AtanH2 = N3.frac (125275800551948063202445899350217316110240139327006446526652980973) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanH2_exact : hsum (-q11EdgeS004G034082P04AtanDown ^ 2) 2 4 = q11EdgeS004G034082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge8 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (-18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P04AtanH2 = N3.frac (125275800551948063202445899350217316110240139327006446526652980973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_611c368145c04944
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P04AtanH3 = N3.frac (15143755329841661410444634429034220912199975) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_cc203f95afef9c96
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18859923852186712689 : Int) * (15143755329841661410444634429034220912199975 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-285610072356960408697345541339734554686104465355840590237982775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH3) = N3.frac (-285610072356960408697345541339734554686104465355840590237982775) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-285610072356960408697345541339734554686104465355840590237982775 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (125275800551948063202445899350217316110240139327006446526652980973 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH3)) = N3.frac (125275800551948063202445899350217316110240139327006446526652980973) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (125275800551948063202445899350217316110240139327006446526652980973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (125275800551948063202445899350217316110240139327006446526652980973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH3)) = q11EdgeS004G034082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P04AtanDown ^ 2) 2 3 q11EdgeS004G034082P04AtanH3 q11EdgeS004G034082P04AtanH2 q11EdgeS004G034082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edecc54c68d0f87c : q11EdgeS004G034082P04AtanH1 = N3.frac (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanH1_exact : hsum (-q11EdgeS004G034082P04AtanDown ^ 2) 1 5 = q11EdgeS004G034082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge8 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (-18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P04AtanH1 = N3.frac (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_edecc54c68d0f87c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P04AtanH2 = N3.frac (125275800551948063202445899350217316110240139327006446526652980973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_611c368145c04944
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18859923852186712689 : Int) * (125275800551948063202445899350217316110240139327006446526652980973 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-2362692058931470623844694828963625486735644292966518065455265133530910956243334666397 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH2) = N3.frac (-2362692058931470623844694828963625486735644292966518065455265133530910956243334666397) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-2362692058931470623844694828963625486735644292966518065455265133530910956243334666397 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH2)) = N3.frac (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH2)) = q11EdgeS004G034082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P04AtanDown ^ 2) 1 4 q11EdgeS004G034082P04AtanH2 q11EdgeS004G034082P04AtanH1 q11EdgeS004G034082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e99385d325239e89 : q11EdgeS004G034082P04AtanH0 = N3.frac (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanH0_exact : hsum (-q11EdgeS004G034082P04AtanDown ^ 2) 0 6 = q11EdgeS004G034082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge8 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (-18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P04AtanH0 = N3.frac (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_e99385d325239e89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P04AtanH1 = N3.frac (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_edecc54c68d0f87c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18859923852186712689 : Int) * (740839447330111280432458749640163902597119700156174161485581982348885416935275267798569 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-4657391854447329193656889531727800353269238454709719832046353460215493435708957898562930132924551309447347 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH1) = N3.frac (-4657391854447329193656889531727800353269238454709719832046353460215493435708957898562930132924551309447347) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-4657391854447329193656889531727800353269238454709719832046353460215493435708957898562930132924551309447347 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH1)) = N3.frac (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P04AtanDown ^ 2)) * q11EdgeS004G034082P04AtanH1)) = q11EdgeS004G034082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P04AtanDown ^ 2) 0 5 q11EdgeS004G034082P04AtanH1 q11EdgeS004G034082P04AtanH0 q11EdgeS004G034082P04AtanH1_exact hBridge33
theorem q11EdgeS004G034082P04AtanP0_exact : (q11EdgeS004G034082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a0b286345d61bb6c : q11EdgeS004G034082P04AtanP1 = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanP1_exact : (q11EdgeS004G034082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P04AtanP1 = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a0b286345d61bb6c
  have hBridge2 : q11EdgeS004G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge10 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18859923852186712689 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04AtanP0 * (q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18859923852186712689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (18859923852186712689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P04AtanP0 * (q11EdgeS004G034082P04AtanDown ^ 2)) = q11EdgeS004G034082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04AtanDown ^ 2) 0 q11EdgeS004G034082P04AtanP0 q11EdgeS004G034082P04AtanP1 q11EdgeS004G034082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_43588cb0f255804e : q11EdgeS004G034082P04AtanP2 = N3.frac (355696727710281292097519177684233610721) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanP2_exact : (q11EdgeS004G034082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P04AtanP2 = N3.frac (355696727710281292097519177684233610721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_43588cb0f255804e
  have hBridge2 : q11EdgeS004G034082P04AtanP1 = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a0b286345d61bb6c
  have hBridge3 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge10 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18859923852186712689 : Int) * (18859923852186712689 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (355696727710281292097519177684233610721 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04AtanP1 * (q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (355696727710281292097519177684233610721) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355696727710281292097519177684233610721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (355696727710281292097519177684233610721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P04AtanP1 * (q11EdgeS004G034082P04AtanDown ^ 2)) = q11EdgeS004G034082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04AtanDown ^ 2) 1 q11EdgeS004G034082P04AtanP1 q11EdgeS004G034082P04AtanP2 q11EdgeS004G034082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4bdc5ce499f3d767 : q11EdgeS004G034082P04AtanP3 = N3.frac (6708413199087896578958668482228225855071562867653897138769) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanP3_exact : (q11EdgeS004G034082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P04AtanP3 = N3.frac (6708413199087896578958668482228225855071562867653897138769) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4bdc5ce499f3d767
  have hBridge2 : q11EdgeS004G034082P04AtanP2 = N3.frac (355696727710281292097519177684233610721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_43588cb0f255804e
  have hBridge3 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge10 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355696727710281292097519177684233610721 : Int) * (18859923852186712689 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (6708413199087896578958668482228225855071562867653897138769 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04AtanP2 * (q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (6708413199087896578958668482228225855071562867653897138769) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6708413199087896578958668482228225855071562867653897138769 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (6708413199087896578958668482228225855071562867653897138769 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P04AtanP2 * (q11EdgeS004G034082P04AtanDown ^ 2)) = q11EdgeS004G034082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04AtanDown ^ 2) 2 q11EdgeS004G034082P04AtanP2 q11EdgeS004G034082P04AtanP3 q11EdgeS004G034082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26e9c828d45e8918 : q11EdgeS004G034082P04AtanP4 = N3.frac (126520162103801991201336586547748028723883644455682989718676227274296966139841) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanP4_exact : (q11EdgeS004G034082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P04AtanP4 = N3.frac (126520162103801991201336586547748028723883644455682989718676227274296966139841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_26e9c828d45e8918
  have hBridge2 : q11EdgeS004G034082P04AtanP3 = N3.frac (6708413199087896578958668482228225855071562867653897138769) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4bdc5ce499f3d767
  have hBridge3 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge10 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6708413199087896578958668482228225855071562867653897138769 : Int) * (18859923852186712689 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (126520162103801991201336586547748028723883644455682989718676227274296966139841 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04AtanP3 * (q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (126520162103801991201336586547748028723883644455682989718676227274296966139841) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126520162103801991201336586547748028723883644455682989718676227274296966139841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (126520162103801991201336586547748028723883644455682989718676227274296966139841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P04AtanP3 * (q11EdgeS004G034082P04AtanDown ^ 2)) = q11EdgeS004G034082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04AtanDown ^ 2) 3 q11EdgeS004G034082P04AtanP3 q11EdgeS004G034082P04AtanP4 q11EdgeS004G034082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_722c1dfe4388d809 : q11EdgeS004G034082P04AtanP5 = N3.frac (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanP5_exact : (q11EdgeS004G034082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P04AtanP5 = N3.frac (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_722c1dfe4388d809
  have hBridge2 : q11EdgeS004G034082P04AtanP4 = N3.frac (126520162103801991201336586547748028723883644455682989718676227274296966139841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_26e9c828d45e8918
  have hBridge3 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge10 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126520162103801991201336586547748028723883644455682989718676227274296966139841 : Int) * (18859923852186712689 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04AtanP4 * (q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P04AtanP4 * (q11EdgeS004G034082P04AtanDown ^ 2)) = q11EdgeS004G034082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04AtanDown ^ 2) 4 q11EdgeS004G034082P04AtanP4 q11EdgeS004G034082P04AtanP5 q11EdgeS004G034082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66f097bc3ca8557d : q11EdgeS004G034082P04AtanP6 = N3.frac (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanP6_exact : (q11EdgeS004G034082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P04AtanP6 = N3.frac (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_66f097bc3ca8557d
  have hBridge2 : q11EdgeS004G034082P04AtanP5 = N3.frac (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_722c1dfe4388d809
  have hBridge3 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4342801383 : Int) * (4342801383 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (18859923852186712689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P04AtanDown ^ 2) = (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanDown) := pow_two q11EdgeS004G034082P04AtanDown
  have hBridge10 : (q11EdgeS004G034082P04AtanDown ^ 2) = N3.frac (18859923852186712689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2386160623044024593422298789812891278283965529479908728525373060977819690146782770520043663142449 : Int) * (18859923852186712689 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P04AtanP5 * (q11EdgeS004G034082P04AtanDown ^ 2)) = N3.frac (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P04AtanP5 * (q11EdgeS004G034082P04AtanDown ^ 2)) = q11EdgeS004G034082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P04AtanDown ^ 2) 5 q11EdgeS004G034082P04AtanP5 q11EdgeS004G034082P04AtanP6 q11EdgeS004G034082P04AtanP5_exact hBridge19
def q11EdgeS004G034082P04AtanSeries : QI := ⟨((58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473 : Rat) / (5005 * 2 ^ 455)), ((58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS004G034082P04AtanShifted : QI := ⟨((34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193 : Rat) / (477313995361328125 * 2 ^ 455)), ((34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G034082P04AtanPositive : QI := ⟨((35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193 : Rat) / (477313995361328125 * 2 ^ 455)), ((35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G034082P04AtanValue : QI := ⟨((881335229537 : Rat) / 1099511627776), ((220333807385 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d7c00a9866f72438 : q11EdgeS004G034082P04AtanSeries.lo = N3.frac (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31703cf45ff40368 : q11EdgeS004G034082P04AtanSeries.hi = N3.frac (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanSeries_exact : atser q11EdgeS004G034082P04AtanRatio = q11EdgeS004G034082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P04AtanRatio q11EdgeS004G034082P04AtanDown q11EdgeS004G034082P04AtanUp q11EdgeS004G034082P04AtanH0 q11EdgeS004G034082P04AtanP6 q11EdgeS004G034082P04AtanSeries
    q11EdgeS004G034082P04AtanDown_exact q11EdgeS004G034082P04AtanUp_exact q11EdgeS004G034082P04AtanH0_exact q11EdgeS004G034082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P04AtanDown = N3.frac (4342801383) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G034082P04AtanUp = N3.frac (138969644257) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P04AtanH0 = N3.frac (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_e99385d325239e89
  have hBridge7 : q11EdgeS004G034082P04AtanP6 = N3.frac (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_66f097bc3ca8557d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (4342801383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4342801383 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4342801383 : Int) * (878339575301730202776509155159575671853408282375078512806925349703749813858357693208394212814473838014082893 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (3814454322363986566910694398939166813418135661962145490151498620671203331910068356174104094619893306144877161197041019 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanH0) = N3.frac (3814454322363986566910694398939166813418135661962145490151498620671203331910068356174104094619893306144877161197041019) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4342801383 : Int) * (45002807649696706741874280451882891955997941856016986293491178710111375426097887438498066542364394449536284842835361 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (195438255299985837569157049158566888140547437037464154946865534800571837284490119861287730823006120305403701524147343392104263 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanP6) = N3.frac (195438255299985837569157049158566888140547437037464154946865534800571837284490119861287730823006120305403701524147343392104263) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195438255299985837569157049158566888140547437037464154946865534800571837284490119861287730823006120305403701524147343392104263 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (195438255299985837569157049158566888140547437037464154946865534800571837284490119861287730823006120305403701524147343392104263 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanP6) / (13 : Rat)) = N3.frac (195438255299985837569157049158566888140547437037464154946865534800571837284490119861287730823006120305403701524147343392104263) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3814454322363986566910694398939166813418135661962145490151498620671203331910068356174104094619893306144877161197041019 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (195438255299985837569157049158566888140547437037464154946865534800571837284490119861287730823006120305403701524147343392104263 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanH0) - ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanP6) / (13 : Rat))) = N3.frac (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3814454322363986566910694398939166813418135661962145490151498620671203331910068356174104094619893306144877161197041019 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (195438255299985837569157049158566888140547437037464154946865534800571837284490119861287730823006120305403701524147343392104263 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (58543066537774282841585808379469816800794747777383014294465055220414731556371248708542461715027140622397701701835302677177982863132141078983 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanH0) + ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanP6) / (13 : Rat))) = N3.frac (58543066537774282841585808379469816800794747777383014294465055220414731556371248708542461715027140622397701701835302677177982863132141078983) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((138969644257 : Int) * 34359738368 - (4342801383 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS004G034082P04AtanUp - q11EdgeS004G034082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((58543066537774282841585808379469816800794747777383014294465055220414731556371248708542461715027140622397701701835302677177982863132141078983 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanH0) + ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P04AtanUp - q11EdgeS004G034082P04AtanDown)) = N3.frac (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082P04AtanSeries.lo = N3.frac (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d7c00a9866f72438
  have hBridge52 : q11EdgeS004G034082P04AtanSeries.hi = N3.frac (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_31703cf45ff40368
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanH0) - ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanP6) / (13 : Rat))) = q11EdgeS004G034082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanH0) + ((q11EdgeS004G034082P04AtanDown * q11EdgeS004G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P04AtanUp - q11EdgeS004G034082P04AtanDown)) = q11EdgeS004G034082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af48eff978d7685a : q11EdgeS004G034082P04AtanShifted.lo = N3.frac (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c1d5ea12d6b54d2 : q11EdgeS004G034082P04AtanShifted.hi = N3.frac (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanShifted_exact : atanS q11EdgeS004G034082P04AtanReduced = q11EdgeS004G034082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P04AtanReduced q11EdgeS004G034082P04AtanRatio q11EdgeS004G034082P04AtanIndex q11EdgeS004G034082P04AtanSeries q11EdgeS004G034082P04AtanShifted
    q11EdgeS004G034082P04AtanIndex_exact q11EdgeS004G034082P04AtanRatio_exact q11EdgeS004G034082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P04AtanSeries.lo = N3.frac (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d7c00a9866f72438
  have hBridge9 : q11EdgeS004G034082P04AtanSeries.hi = N3.frac (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_31703cf45ff40368
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (58543066537623795385004819284541565872942651273514792767946207821105645094574808393833404322733949069663986989200141827004389408720220796473 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P04AtanSeries.lo) = N3.frac (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (58543066538197781737431593241902371823732862216338683470559292340737248960575844034640092215616589838173800901920063511249693827396179642823 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P04AtanSeries.hi) = N3.frac (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P04AtanShifted.lo = N3.frac (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_af48eff978d7685a
  have hBridge21 : q11EdgeS004G034082P04AtanShifted.hi = N3.frac (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1c1d5ea12d6b54d2
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P04AtanSeries.lo) = q11EdgeS004G034082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P04AtanSeries.hi) = q11EdgeS004G034082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7aa4358ff509145c : q11EdgeS004G034082P04AtanPositive.lo = N3.frac (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_743f68a8749e11e9 : q11EdgeS004G034082P04AtanPositive.hi = N3.frac (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P04AtanPositive_exact : atanP q11EdgeS004G034082P04AtanMagnitude = q11EdgeS004G034082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P04AtanMagnitude q11EdgeS004G034082P04AtanReduced q11EdgeS004G034082P04AtanShifted q11EdgeS004G034082P04AtanPositive
    q11EdgeS004G034082P04AtanReduced_exact q11EdgeS004G034082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P04AtanMagnitude = N3.frac (271831601221606746539) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (1 : Int) * 263178893490000000000 < (271831601221606746539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8652707731606746538 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082P04AtanShifted.lo = N3.frac (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_af48eff978d7685a
  have hBridge24 : q11EdgeS004G034082P04AtanShifted.hi = N3.frac (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1c1d5ea12d6b54d2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (34159105712222382729399731056680130519862783515315482774256521899929582470370342460571369584981175955122410217010828178713739150642694525028846761099983127 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P04AtanShifted.hi) = N3.frac (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (34159105712167643125127611923904485879021134483952065918682734084745720994603228820548159760760555989177213593451907587847063647816213925570024548195305193 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P04AtanShifted.lo) = N3.frac (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082P04AtanPositive.lo = N3.frac (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7aa4358ff509145c
  have hBridge46 : q11EdgeS004G034082P04AtanPositive.hi = N3.frac (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_743f68a8749e11e9
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P04AtanShifted.hi) = q11EdgeS004G034082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P04AtanShifted.lo) = q11EdgeS004G034082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082P04AtanValue_exact : atanI q11EdgeS004G034082P04AtanArgument = q11EdgeS004G034082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P04AtanArgument q11EdgeS004G034082P04AtanMagnitude q11EdgeS004G034082P04AtanPositive q11EdgeS004G034082P04AtanValue
    q11EdgeS004G034082P04AtanMagnitude_exact q11EdgeS004G034082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P04AtanArgument = N3.frac (271831601221606746539) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (0 : Int) * 263178893490000000000 ≤ (271831601221606746539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271831601221606746539 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P04AtanPositive.lo = N3.frac (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7aa4358ff509145c
  have hBridge10 : q11EdgeS004G034082P04AtanPositive.hi = N3.frac (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_743f68a8749e11e9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (881335229537 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35163750155038714202992237847654262709818990354353755822387280217018658807046179804979042996108612987396224171600568752260697008274338020022297585430560768 rfl
  have hInt13 : (35595369012760754121764156003452378755115989089836974176951445837946744426628269962755827722825614856040858424762275920420233486894949664055495437442025193 : Int) * 1099511627776 < ((881335229537 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9243327666000256588015643725581365884418985844865322445543120746105116058768720173629187092055286495411593463157270854152153103434845979977702414569439231 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P04AtanPositive.lo) = N3.frac (881335229537) 1099511627776 := root129_rdn_cert (881335229537 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((881335229540 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6536426154143056051049316730479393512995890199332377562965230268800314814711215359360755381040453215565623568535330718615721879230425987675507609642729471 rfl
  have hInt17 : (35595369012815493726258310525333218249912677529066569175496423534126701293735035607594656421375309321879096198762016008700948077895219461546381900905249047 : Int) * 1099511627776 ≤ (881335229540 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37870651666895914739958564842756235081242085999886700704965170694323460051103684619247474707123446267242194066222508887797128232478758012324492390357270528 rfl
  have hBridge18 : (rup q11EdgeS004G034082P04AtanPositive.hi) = N3.frac (881335229540) 1099511627776 := root129_rup_cert (881335229540 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P04AtanValue.lo = N3.frac (881335229537) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082P04AtanValue.hi = N3.frac (220333807385) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (881335229537 : Int) * 1099511627776 = (881335229537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P04AtanPositive.lo) = q11EdgeS004G034082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (881335229540 : Int) * 274877906944 = (220333807385 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P04AtanPositive.hi) = q11EdgeS004G034082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P04 : EV := ⟨⟨((36022091723 : Rat) / 274877906944), ((144088366897 : Rat) / 1099511627776)⟩, ⟨((387248263137 : Rat) / 1099511627776), ((193624131569 : Rat) / 549755813888)⟩, ⟨((881335229537 : Rat) / 1099511627776), ((220333807385 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G034082P04AtU_exact : edge q11EdgeS004G034082P04U q11EdgeS004G034082Y = q11EdgeS004G034082P04 := by
  refine q11Edge082_exact q11EdgeS004G034082P04U q11EdgeS004G034082Y q11EdgeS004G034082P04LogArgument q11EdgeS004G034082P04AtanArgument q11EdgeS004G034082P04LogValue q11EdgeS004G034082P04AtanValue q11EdgeS004G034082P04
    q11EdgeS004G034082P04LogArgument_exact q11EdgeS004G034082P04AtanArgument_exact q11EdgeS004G034082P04LogValue_exact q11EdgeS004G034082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P04U = N3.frac (271831601221606746539) (266039101064644805000) := rfl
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
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (271831601221606746539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271831601221606746539 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P04LogValue.lo = N3.frac (387248263137) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G034082P04LogValue.hi = N3.frac (193624131569) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (387248263137 : Int) * (1099511627776 : Int) = (387248263137 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.lo) = N3.frac (387248263137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (193624131569 : Int) * (549755813888 : Int) = (193624131569 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.hi) = N3.frac (193624131569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P04AtanValue.lo = N3.frac (881335229537) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082P04AtanValue.hi = N3.frac (220333807385) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((387248263137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-712263364639 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.lo) - (1 : Rat)) = N3.frac (-712263364639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (271831601221606746539 : Int) * (-712263364639 : Int) * (292513085063651384148812103680000 : Int) = (-193615690901308523955570208234421 : Int) * 266039101064644805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.lo) - (1 : Rat))) = N3.frac (-193615690901308523955570208234421) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (881335229537 : Int) * (457051695411955287732518912 : Int) = (362420047661410664084578125 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.lo) = N3.frac (362420047661410664084578125) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193615690901308523955570208234421 : Int) * 457051695411955287732518912 + (362420047661410664084578125 : Int) * 292513085063651384148812103680000) * (292513085063651384148812103680000 : Int) = (38333139601994301058559791765579 : Int) * 292513085063651384148812103680000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.lo)) = N3.frac (38333139601994301058559791765579) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((193624131569 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-356131682319 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.hi) - (1 : Rat)) = N3.frac (-356131682319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (271831601221606746539 : Int) * (-356131682319 : Int) * (146256542531825692074406051840000 : Int) = (-96807845450518346177174300743941 : Int) * 266039101064644805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.hi) - (1 : Rat))) = N3.frac (-96807845450518346177174300743941) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (220333807385 : Int) * (114262923852988821933129728 : Int) = (90605011915661078786953125 : Int) * 53207820212928961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.hi) = N3.frac (90605011915661078786953125) (114262923852988821933129728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-96807845450518346177174300743941 : Int) * 114262923852988821933129728 + (90605011915661078786953125 : Int) * 146256542531825692074406051840000) * (146256542531825692074406051840000 : Int) = (19166569801527834670125699256059 : Int) * 146256542531825692074406051840000 * 114262923852988821933129728 := rfl
  have hBridge77 : ((q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.hi)) = N3.frac (19166569801527834670125699256059) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (292513085063651384148812103680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (144088366892 : Int) * 292513085063651384148812103680000 ≤ (38333139601994301058559791765579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191196920354805021381183934562304 rfl
  have hInt80 : (38333139601994301058559791765579 : Int) * 1099511627776 < ((144088366892 : Int)+1) * 292513085063651384148812103680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101316164708846362767628169117695 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.lo))) = N3.frac (144088366892) 1099511627776 := root129_rdn_cert (144088366892 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (146256542531825692074406051840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((144088366897 : Int)-1) * 146256542531825692074406051840000 < (19166569801527834670125699256059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94065673586377058754947432054783 rfl
  have hInt84 : (19166569801527834670125699256059 : Int) * 1099511627776 ≤ (144088366897 : Int) * 146256542531825692074406051840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52190868945448633319458619785216 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.hi))) = N3.frac (144088366897) 1099511627776 := root129_rup_cert (144088366897 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P04.g.lo = N3.frac (36022091723) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (144088366892 : Int) * 274877906944 = (36022091723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.lo))) = q11EdgeS004G034082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P04.g.hi = N3.frac (144088366897) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (144088366897 : Int) * 1099511627776 = (144088366897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P04AtanValue.hi))) = q11EdgeS004G034082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P04.l.lo = N3.frac (387248263137) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (387248263137 : Int) * 1099511627776 = (387248263137 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.lo) = q11EdgeS004G034082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P04.l.hi = N3.frac (193624131569) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (193624131569 : Int) * 549755813888 = (193624131569 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P04LogValue.hi) = q11EdgeS004G034082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P04.a.lo = N3.frac (881335229537) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (881335229537 : Int) * 1099511627776 = (881335229537 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082P04AtanValue.lo = q11EdgeS004G034082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P04.a.hi = N3.frac (220333807385) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (220333807385 : Int) * 274877906944 = (220333807385 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G034082P04AtanValue.hi = q11EdgeS004G034082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P04_exact : edge (q11EdgeS004G034082X - pinnedEdge 4) q11EdgeS004G034082Y = q11EdgeS004G034082P04 := by
  rw [q11EdgeS004G034082P04U_exact]
  exact q11EdgeS004G034082P04AtU_exact

end Li2Lean.P0.Q11Data
end
