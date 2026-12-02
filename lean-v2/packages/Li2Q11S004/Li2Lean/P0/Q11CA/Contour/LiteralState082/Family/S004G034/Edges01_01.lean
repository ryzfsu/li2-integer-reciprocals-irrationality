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
def q11EdgeS004G034082P01U : Rat := ((185798132060424274207 : Rat) / 133019550532322402500)
def q11EdgeS004G034082P01LogArgument : Rat := ((51836728371798049648908855561442725478849 : Rat) / 17694200823821073154304890203372006250000)
def q11EdgeS004G034082P01AtanArgument : Rat := ((185798132060424274207 : Rat) / 131589446745000000000)
theorem q11EdgeS004G034082P01U_exact : q11EdgeS004G034082X - pinnedEdge 1 = q11EdgeS004G034082P01U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (12 : Int) * 266039101064644805000) * (133019550532322402500 : Int) = (185798132060424274207 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 1) = N3.frac (185798132060424274207) (133019550532322402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P01U = N3.frac (185798132060424274207) (133019550532322402500) := rfl
  have hInt9 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (185798132060424274207 : Int) * 133019550532322402500 = (185798132060424274207 : Int) * 133019550532322402500 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 1) = q11EdgeS004G034082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P01LogArgument_exact : q11EdgeS004G034082P01U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P01LogArgument := by
  have hBridge1 : q11EdgeS004G034082P01U = N3.frac (185798132060424274207) (133019550532322402500) := rfl
  have hInt2 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185798132060424274207 : Int) * (185798132060424274207 : Int) * (17694200823821073154304890203372006250000 : Int) = (34520945877142858553883855561442725478849 : Int) * 133019550532322402500 * 133019550532322402500 := rfl
  have hBridge6 : (q11EdgeS004G034082P01U * q11EdgeS004G034082P01U) = N3.frac (34520945877142858553883855561442725478849) (17694200823821073154304890203372006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01U ^ 2) = (q11EdgeS004G034082P01U * q11EdgeS004G034082P01U) := pow_two q11EdgeS004G034082P01U
  have hBridge8 : (q11EdgeS004G034082P01U ^ 2) = N3.frac (34520945877142858553883855561442725478849) (17694200823821073154304890203372006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((34520945877142858553883855561442725478849 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 17694200823821073154304890203372006250000) * (17694200823821073154304890203372006250000 : Int) = (51836728371798049648908855561442725478849 : Int) * 17694200823821073154304890203372006250000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P01U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (51836728371798049648908855561442725478849) (17694200823821073154304890203372006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P01LogArgument = N3.frac (51836728371798049648908855561442725478849) (17694200823821073154304890203372006250000) := rfl
  have hInt23 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51836728371798049648908855561442725478849 : Int) * 17694200823821073154304890203372006250000 = (51836728371798049648908855561442725478849 : Int) * 17694200823821073154304890203372006250000 := rfl
  have hBridge26 : ((q11EdgeS004G034082P01U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P01AtanArgument_exact : q11EdgeS004G034082P01U / q11EdgeS004G034082Y = q11EdgeS004G034082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P01U = N3.frac (185798132060424274207) (133019550532322402500) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131589446745000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185798132060424274207 : Int) * 53207820212928961 * (131589446745000000000 : Int) = (185798132060424274207 : Int) * 133019550532322402500 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P01U / q11EdgeS004G034082Y) = N3.frac (185798132060424274207) (131589446745000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P01AtanArgument = N3.frac (185798132060424274207) (131589446745000000000) := rfl
  have hInt10 : (131589446745000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131589446745000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (185798132060424274207 : Int) * 131589446745000000000 = (185798132060424274207 : Int) * 131589446745000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P01U / q11EdgeS004G034082Y) = q11EdgeS004G034082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P01LogK : Int := 2
def q11EdgeS004G034082P01LogDown : Rat := ((805279172511 : Rat) / 1099511627776)
def q11EdgeS004G034082P01LogUp : Rat := ((25164974141 : Rat) / 34359738368)
def q11EdgeS004G034082P01LogY : Rat := ((-294232455265 : Rat) / 1904790800287)
theorem q11EdgeS004G034082P01LogK_exact : logRed q11EdgeS004G034082P01LogArgument = q11EdgeS004G034082P01LogK := by
  have hBridge1 : q11EdgeS004G034082P01LogArgument = N3.frac (51836728371798049648908855561442725478849) (17694200823821073154304890203372006250000) := rfl
  have hInt2 : (17694200823821073154304890203372006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7695447236039558717631059408663298073649 : Int) * 51836728371798049648908855561442725478849 + (-22544494212875250638602435118915983563007 : Int) * 17694200823821073154304890203372006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P01LogArgument.num = (51836728371798049648908855561442725478849 : Int) ∧ q11EdgeS004G034082P01LogArgument.den = (17694200823821073154304890203372006250000 : Nat) := N3.canonical hInt2 (7695447236039558717631059408663298073649) (-22544494212875250638602435118915983563007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51836728371798049648908855561442725478849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51836728371798049648908855561442725478849 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51836728371798049648908855561442725478849 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 17694200823821073154304890203372006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (17694200823821073154304890203372006250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 17694200823821073154304890203372006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51836728371798049648908855561442725478849 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (51836728371798049648908855561442725478849 : Int) * 17694200823821073154304890203372006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P01LogArgument / pow2z (2 : Int)) = N3.frac (51836728371798049648908855561442725478849) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51836728371798049648908855561442725478849 : Int) * 3 ≤ (4 : Int) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127597028065743021522151676569623923563453 rfl
  have hBridge42 : (q11EdgeS004G034082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt45 : (2 : Int) * 70776803295284292617219560813488025000000 ≤ (51836728371798049648908855561442725478849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13956578524825563712287445057352126436547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 133 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51836728371798049648908855561442725478849 : Int) - (Nat.log2 17694200823821073154304890203372006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G034082P01LogDown_exact : rdn (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK) = q11EdgeS004G034082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogArgument = N3.frac (51836728371798049648908855561442725478849) (17694200823821073154304890203372006250000) := rfl
  have hInt10 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51836728371798049648908855561442725478849 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (51836728371798049648908855561442725478849 : Int) * 17694200823821073154304890203372006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK) = N3.frac (51836728371798049648908855561442725478849) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70776803295284292617219560813488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (805279172511 : Int) * 70776803295284292617219560813488025000000 ≤ (51836728371798049648908855561442725478849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57682554123286679134682694635492273909824 rfl
  have hInt18 : (51836728371798049648908855561442725478849 : Int) * 1099511627776 < ((805279172511 : Int)+1) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13094249171997613482536866177995751090175 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK)) = N3.frac (805279172511) 1099511627776 := root129_rdn_cert (805279172511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P01LogDown = N3.frac (805279172511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805279172511 : Int) * 1099511627776 = (805279172511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK)) = q11EdgeS004G034082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P01LogUp_exact : rup (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK) = q11EdgeS004G034082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogArgument = N3.frac (51836728371798049648908855561442725478849) (17694200823821073154304890203372006250000) := rfl
  have hInt10 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51836728371798049648908855561442725478849 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (51836728371798049648908855561442725478849 : Int) * 17694200823821073154304890203372006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK) = N3.frac (51836728371798049648908855561442725478849) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70776803295284292617219560813488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((805279172512 : Int)-1) * 70776803295284292617219560813488025000000 < (51836728371798049648908855561442725478849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57682554123286679134682694635492273909823 rfl
  have hInt18 : (51836728371798049648908855561442725478849 : Int) * 1099511627776 ≤ (805279172512 : Int) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13094249171997613482536866177995751090176 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK)) = N3.frac (805279172512) 1099511627776 := root129_rup_cert (805279172512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P01LogUp = N3.frac (25164974141) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805279172512 : Int) * 34359738368 = (25164974141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P01LogArgument / pow2z q11EdgeS004G034082P01LogK)) = q11EdgeS004G034082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P01LogY_exact : logCoordinate q11EdgeS004G034082P01LogDown = q11EdgeS004G034082P01LogY := by
  have hBridge1 : q11EdgeS004G034082P01LogDown = N3.frac (805279172511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((805279172511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-294232455265 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P01LogDown - (1 : Rat)) = N3.frac (-294232455265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((805279172511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1904790800287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P01LogDown + (1 : Rat)) = N3.frac (1904790800287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-294232455265 : Int) * 1099511627776 * (1904790800287 : Int) = (-294232455265 : Int) * 1099511627776 * (1904790800287 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P01LogDown - (1 : Rat)) / (q11EdgeS004G034082P01LogDown + (1 : Rat))) = N3.frac (-294232455265) (1904790800287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P01LogDown = ((q11EdgeS004G034082P01LogDown - (1 : Rat)) / (q11EdgeS004G034082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P01LogDown = N3.frac (-294232455265) (1904790800287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt23 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-294232455265 : Int) * 1904790800287 = (-294232455265 : Int) * 1904790800287 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P01LogDown = q11EdgeS004G034082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P01LogH0 : Rat := ((62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476 : Rat) / 62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051)
def q11EdgeS004G034082P01LogH1 : Rat := ((5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113 : Rat) / 17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179)
def q11EdgeS004G034082P01LogH2 : Rat := ((4810565242804242341179507131039410824412885849956562455956604228556110515616 : Rat) / 23642255590672268687825923801181202618679237421802919262863289141537787457455)
def q11EdgeS004G034082P01LogH3 : Rat := ((1327898106844556572936164956685857329704612247056239 : Rat) / 9122678589133714477065988560614029615865476296747573)
def q11EdgeS004G034082P01LogH4 : Rat := ((40689662561019321148088084 : Rat) / 359194571292941002008954531)
def q11EdgeS004G034082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P01LogP1 : Rat := ((86572737731270226220225 : Rat) / 3628227992857989919282369)
def q11EdgeS004G034082P01LogP2 : Rat := ((7494838918287299475744229767829047090199050625 : Rat) / 13164038368158318148724370217336262071955954252161)
def q11EdgeS004G034082P01LogP3 : Rat := ((648848724011003419213943004294820102262465483042464655968277173890625 : Rat) / 47762132506408623611769543032689298219554014993541251036087452811187449409)
def q11EdgeS004G034082P01LogP4 : Rat := ((56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625 : Rat) / 173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921)
def q11EdgeS004G034082P01LogP5 : Rat := ((4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625 : Rat) / 628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849)
def q11EdgeS004G034082P01LogP6 : Rat := ((421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625 : Rat) / 2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281)
theorem q11EdgeS004G034082P01LogH6_exact : hsum (q11EdgeS004G034082P01LogY ^ 2) 6 0 = q11EdgeS004G034082P01LogH6 := by
  have hBridge1 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt2 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge6 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge8 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P01LogH5_exact : hsum (q11EdgeS004G034082P01LogY ^ 2) 5 1 = q11EdgeS004G034082P01LogH5 := by
  have hBridge1 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt2 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge6 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge8 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86572737731270226220225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3628227992857989919282369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH6)) = q11EdgeS004G034082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 5 0 q11EdgeS004G034082P01LogH6 q11EdgeS004G034082P01LogH5 q11EdgeS004G034082P01LogH6_exact hBridge32
theorem q11EdgeS004G034082P01LogH4_exact : hsum (q11EdgeS004G034082P01LogY ^ 2) 4 2 = q11EdgeS004G034082P01LogH4 := by
  have hBridge1 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt2 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge6 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge8 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogH4 = N3.frac (40689662561019321148088084) (359194571292941002008954531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39910507921437889112106059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86572737731270226220225 : Int) * (1 : Int) * (39910507921437889112106059 : Int) = (86572737731270226220225 : Int) * 3628227992857989919282369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH5) = N3.frac (86572737731270226220225) (39910507921437889112106059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39910507921437889112106059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359194571292941002008954531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39910507921437889112106059 + (86572737731270226220225 : Int) * 9) * (359194571292941002008954531 : Int) = (40689662561019321148088084 : Int) * 9 * 39910507921437889112106059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH5)) = N3.frac (40689662561019321148088084) (359194571292941002008954531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359194571292941002008954531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359194571292941002008954531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40689662561019321148088084 : Int) * 359194571292941002008954531 = (40689662561019321148088084 : Int) * 359194571292941002008954531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH5)) = q11EdgeS004G034082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 4 1 q11EdgeS004G034082P01LogH5 q11EdgeS004G034082P01LogH4 q11EdgeS004G034082P01LogH5_exact hBridge32
theorem q11EdgeS004G034082P01LogH3_exact : hsum (q11EdgeS004G034082P01LogY ^ 2) 3 3 = q11EdgeS004G034082P01LogH3 := by
  have hBridge1 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt2 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge6 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge8 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogH3 = N3.frac (1327898106844556572936164956685857329704612247056239) (9122678589133714477065988560614029615865476296747573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P01LogH4 = N3.frac (40689662561019321148088084) (359194571292941002008954531) := rfl
  have hInt19 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359194571292941002008954531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1303239798447673496723712651516289945123639470963939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86572737731270226220225 : Int) * (40689662561019321148088084 : Int) * (1303239798447673496723712651516289945123639470963939 : Int) = (3522615485269010887493186452795340654424682298900 : Int) * 3628227992857989919282369 * 359194571292941002008954531 := rfl
  have hBridge23 : ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH4) = N3.frac (3522615485269010887493186452795340654424682298900) (1303239798447673496723712651516289945123639470963939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1303239798447673496723712651516289945123639470963939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9122678589133714477065988560614029615865476296747573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1303239798447673496723712651516289945123639470963939 + (3522615485269010887493186452795340654424682298900 : Int) * 7) * (9122678589133714477065988560614029615865476296747573 : Int) = (1327898106844556572936164956685857329704612247056239 : Int) * 7 * 1303239798447673496723712651516289945123639470963939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH4)) = N3.frac (1327898106844556572936164956685857329704612247056239) (9122678589133714477065988560614029615865476296747573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9122678589133714477065988560614029615865476296747573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9122678589133714477065988560614029615865476296747573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1327898106844556572936164956685857329704612247056239 : Int) * 9122678589133714477065988560614029615865476296747573 = (1327898106844556572936164956685857329704612247056239 : Int) * 9122678589133714477065988560614029615865476296747573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH4)) = q11EdgeS004G034082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 3 2 q11EdgeS004G034082P01LogH4 q11EdgeS004G034082P01LogH3 q11EdgeS004G034082P01LogH4_exact hBridge32
theorem q11EdgeS004G034082P01LogH2_exact : hsum (q11EdgeS004G034082P01LogY ^ 2) 2 4 = q11EdgeS004G034082P01LogH2 := by
  have hBridge1 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt2 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge6 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge8 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogH2 = N3.frac (4810565242804242341179507131039410824412885849956562455956604228556110515616) (23642255590672268687825923801181202618679237421802919262863289141537787457455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P01LogH3 = N3.frac (1327898106844556572936164956685857329704612247056239) (9122678589133714477065988560614029615865476296747573) := rfl
  have hInt19 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9122678589133714477065988560614029615865476296747573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4728451118134453737565184760236240523735847484360583852572657828307557491491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86572737731270226220225 : Int) * (1327898106844556572936164956685857329704612247056239 : Int) * (4728451118134453737565184760236240523735847484360583852572657828307557491491 : Int) = (16422824933957720722864474160634060135407673119195720676789280049710604825 : Int) * 3628227992857989919282369 * 9122678589133714477065988560614029615865476296747573 := rfl
  have hBridge23 : ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH3) = N3.frac (16422824933957720722864474160634060135407673119195720676789280049710604825) (4728451118134453737565184760236240523735847484360583852572657828307557491491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4728451118134453737565184760236240523735847484360583852572657828307557491491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23642255590672268687825923801181202618679237421802919262863289141537787457455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4728451118134453737565184760236240523735847484360583852572657828307557491491 + (16422824933957720722864474160634060135407673119195720676789280049710604825 : Int) * 5) * (23642255590672268687825923801181202618679237421802919262863289141537787457455 : Int) = (4810565242804242341179507131039410824412885849956562455956604228556110515616 : Int) * 5 * 4728451118134453737565184760236240523735847484360583852572657828307557491491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH3)) = N3.frac (4810565242804242341179507131039410824412885849956562455956604228556110515616) (23642255590672268687825923801181202618679237421802919262863289141537787457455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23642255590672268687825923801181202618679237421802919262863289141537787457455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23642255590672268687825923801181202618679237421802919262863289141537787457455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4810565242804242341179507131039410824412885849956562455956604228556110515616 : Int) * 23642255590672268687825923801181202618679237421802919262863289141537787457455 = (4810565242804242341179507131039410824412885849956562455956604228556110515616 : Int) * 23642255590672268687825923801181202618679237421802919262863289141537787457455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH3)) = q11EdgeS004G034082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 2 3 q11EdgeS004G034082P01LogH3 q11EdgeS004G034082P01LogH2 q11EdgeS004G034082P01LogH3_exact hBridge32
theorem q11EdgeS004G034082P01LogH1_exact : hsum (q11EdgeS004G034082P01LogY ^ 2) 1 5 = q11EdgeS004G034082P01LogH1 := by
  have hBridge1 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt2 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge6 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge8 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogH1 = N3.frac (5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113) (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P01LogH2 = N3.frac (4810565242804242341179507131039410824412885849956562455956604228556110515616) (23642255590672268687825923801181202618679237421802919262863289141537787457455) := rfl
  have hInt19 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23642255590672268687825923801181202618679237421802919262863289141537787457455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86572737731270226220225 : Int) * (4810565242804242341179507131039410824412885849956562455956604228556110515616 : Int) * (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) = (83292760620891189607961528366954201161381694501544508907974096989812206536636823532251657503506720 : Int) * 3628227992857989919282369 * 23642255590672268687825923801181202618679237421802919262863289141537787457455 := rfl
  have hBridge23 : ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH2) = N3.frac (83292760620891189607961528366954201161381694501544508907974096989812206536636823532251657503506720) (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 + (83292760620891189607961528366954201161381694501544508907974096989812206536636823532251657503506720 : Int) * 3) * (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) = (5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113 : Int) * 3 * 17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH2)) = N3.frac (5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113) (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113 : Int) * 17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 = (5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113 : Int) * 17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH2)) = q11EdgeS004G034082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 1 4 q11EdgeS004G034082P01LogH2 q11EdgeS004G034082P01LogH1 q11EdgeS004G034082P01LogH2_exact hBridge32
theorem q11EdgeS004G034082P01LogH0_exact : hsum (q11EdgeS004G034082P01LogY ^ 2) 0 6 = q11EdgeS004G034082P01LogH0 := by
  have hBridge1 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt2 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge6 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge8 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P01LogH0 = N3.frac (62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476) (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P01LogH1 = N3.frac (5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113) (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179) := rfl
  have hInt19 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86572737731270226220225 : Int) * (5801925663846253610755239088007035567208319141164090147680299754081927676326088154734112651018114113 : Int) * (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) = (502288588832487614992992671448993864309082954198879785427059938932707330863729243783937496592214267436532677077763718535425 : Int) * 3628227992857989919282369 * 17155898709676087263441832678920244098140812339987636916316976971276346409368353993605582980543822179 := rfl
  have hBridge23 : ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH1) = N3.frac (502288588832487614992992671448993864309082954198879785427059938932707330863729243783937496592214267436532677077763718535425) (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 + (502288588832487614992992671448993864309082954198879785427059938932707330863729243783937496592214267436532677077763718535425 : Int) * 1) * (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) = (62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476 : Int) * 1 * 62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH1)) = N3.frac (62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476) (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476 : Int) * 62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 = (62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476 : Int) * 62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P01LogY ^ 2) * q11EdgeS004G034082P01LogH1)) = q11EdgeS004G034082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 0 5 q11EdgeS004G034082P01LogH1 q11EdgeS004G034082P01LogH0 q11EdgeS004G034082P01LogH1_exact hBridge32
theorem q11EdgeS004G034082P01LogP0_exact : (q11EdgeS004G034082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P01LogP0 := by
  have hBridge1 : q11EdgeS004G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P01LogP1_exact : (q11EdgeS004G034082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P01LogP1 := by
  have hBridge1 : q11EdgeS004G034082P01LogP1 = N3.frac (86572737731270226220225) (3628227992857989919282369) := rfl
  have hBridge2 : q11EdgeS004G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt4 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge8 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge10 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (86572737731270226220225 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1 * 3628227992857989919282369 := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogP0 * (q11EdgeS004G034082P01LogY ^ 2)) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86572737731270226220225 : Int) * 3628227992857989919282369 = (86572737731270226220225 : Int) * 3628227992857989919282369 := rfl
  have hBridge19 : (q11EdgeS004G034082P01LogP0 * (q11EdgeS004G034082P01LogY ^ 2)) = q11EdgeS004G034082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 0 q11EdgeS004G034082P01LogP0 q11EdgeS004G034082P01LogP1 q11EdgeS004G034082P01LogP0_exact hBridge19
theorem q11EdgeS004G034082P01LogP2_exact : (q11EdgeS004G034082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P01LogP2 := by
  have hBridge1 : q11EdgeS004G034082P01LogP2 = N3.frac (7494838918287299475744229767829047090199050625) (13164038368158318148724370217336262071955954252161) := rfl
  have hBridge2 : q11EdgeS004G034082P01LogP1 = N3.frac (86572737731270226220225) (3628227992857989919282369) := rfl
  have hBridge3 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt4 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge8 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge10 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge9.trans hBridge8
  have hInt11 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13164038368158318148724370217336262071955954252161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86572737731270226220225 : Int) * (86572737731270226220225 : Int) * (13164038368158318148724370217336262071955954252161 : Int) = (7494838918287299475744229767829047090199050625 : Int) * 3628227992857989919282369 * 3628227992857989919282369 := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogP1 * (q11EdgeS004G034082P01LogY ^ 2)) = N3.frac (7494838918287299475744229767829047090199050625) (13164038368158318148724370217336262071955954252161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13164038368158318148724370217336262071955954252161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13164038368158318148724370217336262071955954252161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7494838918287299475744229767829047090199050625 : Int) * 13164038368158318148724370217336262071955954252161 = (7494838918287299475744229767829047090199050625 : Int) * 13164038368158318148724370217336262071955954252161 := rfl
  have hBridge19 : (q11EdgeS004G034082P01LogP1 * (q11EdgeS004G034082P01LogY ^ 2)) = q11EdgeS004G034082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 1 q11EdgeS004G034082P01LogP1 q11EdgeS004G034082P01LogP2 q11EdgeS004G034082P01LogP1_exact hBridge19
theorem q11EdgeS004G034082P01LogP3_exact : (q11EdgeS004G034082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P01LogP3 := by
  have hBridge1 : q11EdgeS004G034082P01LogP3 = N3.frac (648848724011003419213943004294820102262465483042464655968277173890625) (47762132506408623611769543032689298219554014993541251036087452811187449409) := rfl
  have hBridge2 : q11EdgeS004G034082P01LogP2 = N3.frac (7494838918287299475744229767829047090199050625) (13164038368158318148724370217336262071955954252161) := rfl
  have hBridge3 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt4 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge8 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge10 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge9.trans hBridge8
  have hInt11 : (13164038368158318148724370217336262071955954252161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47762132506408623611769543032689298219554014993541251036087452811187449409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7494838918287299475744229767829047090199050625 : Int) * (86572737731270226220225 : Int) * (47762132506408623611769543032689298219554014993541251036087452811187449409 : Int) = (648848724011003419213943004294820102262465483042464655968277173890625 : Int) * 13164038368158318148724370217336262071955954252161 * 3628227992857989919282369 := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogP2 * (q11EdgeS004G034082P01LogY ^ 2)) = N3.frac (648848724011003419213943004294820102262465483042464655968277173890625) (47762132506408623611769543032689298219554014993541251036087452811187449409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47762132506408623611769543032689298219554014993541251036087452811187449409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47762132506408623611769543032689298219554014993541251036087452811187449409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (648848724011003419213943004294820102262465483042464655968277173890625 : Int) * 47762132506408623611769543032689298219554014993541251036087452811187449409 = (648848724011003419213943004294820102262465483042464655968277173890625 : Int) * 47762132506408623611769543032689298219554014993541251036087452811187449409 := rfl
  have hBridge19 : (q11EdgeS004G034082P01LogP2 * (q11EdgeS004G034082P01LogY ^ 2)) = q11EdgeS004G034082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 2 q11EdgeS004G034082P01LogP2 q11EdgeS004G034082P01LogP3 q11EdgeS004G034082P01LogP2_exact hBridge19
theorem q11EdgeS004G034082P01LogP4_exact : (q11EdgeS004G034082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P01LogP4 := by
  have hBridge1 : q11EdgeS004G034082P01LogP4 = N3.frac (56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625) (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921) := rfl
  have hBridge2 : q11EdgeS004G034082P01LogP3 = N3.frac (648848724011003419213943004294820102262465483042464655968277173890625) (47762132506408623611769543032689298219554014993541251036087452811187449409) := rfl
  have hBridge3 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt4 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge8 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge10 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge9.trans hBridge8
  have hInt11 : (47762132506408623611769543032689298219554014993541251036087452811187449409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648848724011003419213943004294820102262465483042464655968277173890625 : Int) * (86572737731270226220225 : Int) * (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 : Int) = (56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625 : Int) * 47762132506408623611769543032689298219554014993541251036087452811187449409 * 3628227992857989919282369 := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogP3 * (q11EdgeS004G034082P01LogY ^ 2)) = N3.frac (56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625) (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625 : Int) * 173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 = (56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625 : Int) * 173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 := rfl
  have hBridge19 : (q11EdgeS004G034082P01LogP3 * (q11EdgeS004G034082P01LogY ^ 2)) = q11EdgeS004G034082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 3 q11EdgeS004G034082P01LogP3 q11EdgeS004G034082P01LogP4 q11EdgeS004G034082P01LogP3_exact hBridge19
theorem q11EdgeS004G034082P01LogP5_exact : (q11EdgeS004G034082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P01LogP5 := by
  have hBridge1 : q11EdgeS004G034082P01LogP5 = N3.frac (4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625) (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849) := rfl
  have hBridge2 : q11EdgeS004G034082P01LogP4 = N3.frac (56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625) (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921) := rfl
  have hBridge3 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt4 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge8 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge10 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge9.trans hBridge8
  have hInt11 : (173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56172610411073937307940241544481402273664194166656254615350897688297421532877483651312890625 : Int) * (86572737731270226220225 : Int) * (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 : Int) = (4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625 : Int) * 173291906158344315792341744231517617152937498383713504205221989608851983933013676703086696773169921 * 3628227992857989919282369 := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogP4 * (q11EdgeS004G034082P01LogY ^ 2)) = N3.frac (4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625) (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625 : Int) * 628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 = (4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625 : Int) * 628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 := rfl
  have hBridge19 : (q11EdgeS004G034082P01LogP4 * (q11EdgeS004G034082P01LogY ^ 2)) = q11EdgeS004G034082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 4 q11EdgeS004G034082P01LogP4 q11EdgeS004G034082P01LogP5 q11EdgeS004G034082P01LogP4_exact hBridge19
theorem q11EdgeS004G034082P01LogP6_exact : (q11EdgeS004G034082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P01LogP6 := by
  have hBridge1 : q11EdgeS004G034082P01LogP6 = N3.frac (421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625) (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281) := rfl
  have hBridge2 : q11EdgeS004G034082P01LogP5 = N3.frac (4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625) (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849) := rfl
  have hBridge3 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hInt4 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge8 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge10 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge9.trans hBridge8
  have hInt11 : (628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4863016668798723384801402708612912112797776095499612032296107565515948346633723688336794141872717186167412587890625 : Int) * (86572737731270226220225 : Int) * (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 : Int) = (421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625 : Int) * 628742544859424739508947678581703987254913440227275345753958924146125271800936558094515057786785862835992141373169616422849 * 3628227992857989919282369 := rfl
  have hBridge15 : (q11EdgeS004G034082P01LogP5 * (q11EdgeS004G034082P01LogY ^ 2)) = N3.frac (421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625) (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625 : Int) * 2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 = (421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625 : Int) * 2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 := rfl
  have hBridge19 : (q11EdgeS004G034082P01LogP5 * (q11EdgeS004G034082P01LogY ^ 2)) = q11EdgeS004G034082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01LogY ^ 2) 5 q11EdgeS004G034082P01LogP5 q11EdgeS004G034082P01LogP6 q11EdgeS004G034082P01LogP5_exact hBridge19
def q11EdgeS004G034082P01LogPositive : QI := ⟨((295455814357 : Rat) / 274877906944), ((590911628779 : Rat) / 549755813888)⟩
theorem q11EdgeS004G034082P01LogPositive_exact : logPos q11EdgeS004G034082P01LogArgument q11EdgeS004G034082P01LogK = q11EdgeS004G034082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P01LogArgument q11EdgeS004G034082P01LogK q11EdgeS004G034082P01LogDown q11EdgeS004G034082P01LogUp q11EdgeS004G034082P01LogY q11EdgeS004G034082P01LogH0 q11EdgeS004G034082P01LogP6 q11EdgeS004G034082P01LogPositive
    q11EdgeS004G034082P01LogDown_exact q11EdgeS004G034082P01LogUp_exact q11EdgeS004G034082P01LogY_exact q11EdgeS004G034082P01LogH0_exact q11EdgeS004G034082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P01LogDown = N3.frac (805279172511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P01LogUp = N3.frac (25164974141) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G034082P01LogY = N3.frac (-294232455265) (1904790800287) := rfl
  have hBridge7 : q11EdgeS004G034082P01LogH0 = N3.frac (62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476) (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051) := rfl
  have hBridge8 : q11EdgeS004G034082P01LogP6 = N3.frac (421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625) (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (805279172511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805279172510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1904790800287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1904790800286 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-294232455265 : Int) * 1 < (0 : Int) * 1904790800287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294232455264 rfl
  have hBridge16 : q11EdgeS004G034082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082P01LogY) = N3.frac (294232455265) (1904790800287) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-294232455265) (1904790800287))
  have hInt18 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-294232455265 : Int) * (62747800529915536826378812851037688602545513536699139015068993429399109239156448495140928217484014688199754673021555744397476 : Int) * (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 : Int) = (-18462439412395516483495964124136753820577473176813281356015303770104252345040947918182829731621441542598337240213789602944134131548911140 : Int) * 1904790800287 * 62245511941083049211385820179588694738236430582500259229641933490466401908292719251356990720891800420763221995943792025862051 := rfl
  have hBridge22 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0) = N3.frac (-18462439412395516483495964124136753820577473176813281356015303770104252345040947918182829731621441542598337240213789602944134131548911140) (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18462439412395516483495964124136753820577473176813281356015303770104252345040947918182829731621441542598337240213789602944134131548911140 : Int) * (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 : Int) = (-36924878824791032966991928248273507641154946353626562712030607540208504690081895836365659463242883085196674480427579205888268263097822280 : Int) * 1 * 118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) = N3.frac (-36924878824791032966991928248273507641154946353626562712030607540208504690081895836365659463242883085196674480427579205888268263097822280) (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4345249348629719982884134312303036949374073594103597350687020839484230382812283873693104767202192557020683115735474739289299861699452539026873609606369601743647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294232455265 : Int) * (421004666650707285033329077925238856407621502848620583768295540794018403686273838863970432096500247940159897798591482196365644199462890625 : Int) * (4345249348629719982884134312303036949374073594103597350687020839484230382812283873693104767202192557020683115735474739289299861699452539026873609606369601743647 : Int) = (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625 : Int) * 1904790800287 * 2281221301559735310217001404180846288408244469329876639465786082102848132849427065463209502804324458998774036499350265033822263124509814678934449281 := rfl
  have hBridge32 : ((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) = N3.frac (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625) (4345249348629719982884134312303036949374073594103597350687020839484230382812283873693104767202192557020683115735474739289299861699452539026873609606369601743647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1904790800287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-294232455265 : Int) * (-294232455265 : Int) * (3628227992857989919282369 : Int) = (86572737731270226220225 : Int) * 1904790800287 * 1904790800287 := rfl
  have hBridge37 : (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) = N3.frac (86572737731270226220225) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082P01LogY ^ 2) = (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogY) := pow_two q11EdgeS004G034082P01LogY
  have hBridge39 : (q11EdgeS004G034082P01LogY ^ 2) = N3.frac (86572737731270226220225) (3628227992857989919282369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3628227992857989919282369 - (86572737731270226220225 : Int) * 1) * (3628227992857989919282369 : Int) = (3541655255126719693062144 : Int) * 1 * 3628227992857989919282369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2)) = N3.frac (3541655255126719693062144) (3628227992857989919282369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4345249348629719982884134312303036949374073594103597350687020839484230382812283873693104767202192557020683115735474739289299861699452539026873609606369601743647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3628227992857989919282369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4241567845434113787897328070131914981948115301542002169840624427325124774721459280409401462157712198024564708077875676156099308062010073606451897070662002409472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3541655255126719693062144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625 : Int) * 3628227992857989919282369 * (4241567845434113787897328070131914981948115301542002169840624427325124774721459280409401462157712198024564708077875676156099308062010073606451897070662002409472 : Int) = (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625 : Int) * 4345249348629719982884134312303036949374073594103597350687020839484230382812283873693104767202192557020683115735474739289299861699452539026873609606369601743647 * (3541655255126719693062144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))) = N3.frac (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625) (4241567845434113787897328070131914981948115301542002169840624427325124774721459280409401462157712198024564708077875676156099308062010073606451897070662002409472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4241567845434113787897328070131914981948115301542002169840624427325124774721459280409401462157712198024564708077875676156099308062010073606451897070662002409472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625 : Int) * (2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 : Int) = (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625 : Int) * 1 * 4241567845434113787897328070131914981948115301542002169840624427325124774721459280409401462157712198024564708077875676156099308062010073606451897070662002409472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2)))) = N3.frac (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625) (2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G034082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G034082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G034082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25164974141 : Int) * 1099511627776 - (805279172511 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G034082P01LogUp - q11EdgeS004G034082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (805279172511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (805279172511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (805279172511 : Int) = (1 : Int) * 1099511627776 * (805279172511 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082P01LogUp - q11EdgeS004G034082P01LogDown) / q11EdgeS004G034082P01LogDown) = N3.frac (1) (805279172511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36924878824791032966991928248273507641154946353626562712030607540208504690081895836365659463242883085196674480427579205888268263097822280 : Int) * 2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 - (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625 : Int) * 118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637) * (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 : Int) = (-1981442290291899945019672078289183127809121941890301241611713044083138237868589094210291702440572028440548769198457330255035722636437829690688981945393869471395 : Int) * 118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 * 2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) = N3.frac (-1981442290291899945019672078289183127809121941890301241611713044083138237868589094210291702440572028440548769198457330255035722636437829690688981945393869471395) (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3033805736613831845210071613882957684002958751827718379383533783429950314560980282122660729044231556433127909716040379635881882711894564823950693896290304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1981442290291899945019672078289183127809121941890301241611713044083138237868589094210291702440572028440548769198457330255035722636437829690688981945393869471395 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208) * (3033805736613831845210071613882957684002958751827718379383533783429950314560980282122660729044231556433127909716040379635881882711894564823950693896290304000000000000000000000 : Int) = (3260922474554650143382639786102876660144263731273074293618584898125991247165451778321335656539315296167113373147845788285139955217751580237727262831092820843084611331686876161 : Int) * 6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) + ((q11EdgeS004G034082P01LogK : Rat) * L2.lo)) = N3.frac (3260922474554650143382639786102876660144263731273074293618584898125991247165451778321335656539315296167113373147845788285139955217751580237727262831092820843084611331686876161) (3033805736613831845210071613882957684002958751827718379383533783429950314560980282122660729044231556433127909716040379635881882711894564823950693896290304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36924878824791032966991928248273507641154946353626562712030607540208504690081895836365659463242883085196674480427579205888268263097822280 : Int) * 2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 + (123873236746660468624178601954661540832395252441958825980563202831975002542208278388082998582116229365114505525971040265352198352501371702847900390625 : Int) * 118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637) * (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 : Int) = (-1981442289548660524539709266544111516081152696895929726959960088199759020876739078957042032112074036947851393007770297099209481044324639575680751728306467127645 : Int) * 118564678504529596100885800652202623912943116588258990355414616605759524975782272684647693865979525573801860956990417080811265125353208637 * 2120783922717056893948664035065957490974057650771001084920312213662562387360729640204700731078856099012282354038937838078049654031005036803225948535331001204736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) = N3.frac (-1981442289548660524539709266544111516081152696895929726959960088199759020876739078957042032112074036947851393007770297099209481044324639575680751728306467127645) (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (805279172511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (578395615286470061985999282290715679356561177483000295887357876453426105643835356419463835748778936094258823828801228566740814735728646400879804145999363964928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1981442289548660524539709266544111516081152696895929726959960088199759020876739078957042032112074036947851393007770297099209481044324639575680751728306467127645 : Int) * 805279172511 + (1 : Int) * 6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208) * (578395615286470061985999282290715679356561177483000295887357876453426105643835356419463835748778936094258823828801228566740814735728646400879804145999363964928 : Int) = (-180131117230978156541299996938731610170514772172587008629225841681765705975683819214480741797414655218908431438434549848899382273392840797499269401661952040247 : Int) * 6362351768151170681845992105197872472922172952313003254760936640987687162082188920614102193236568297036847062116813514234148962093015110409677845605993003614208 * 805279172511 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) + ((q11EdgeS004G034082P01LogUp - q11EdgeS004G034082P01LogDown) / q11EdgeS004G034082P01LogDown)) = N3.frac (-180131117230978156541299996938731610170514772172587008629225841681765705975683819214480741797414655218908431438434549848899382273392840797499269401661952040247) (578395615286470061985999282290715679356561177483000295887357876453426105643835356419463835748778936094258823828801228566740814735728646400879804145999363964928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (578395615286470061985999282290715679356561177483000295887357876453426105643835356419463835748778936094258823828801228566740814735728646400879804145999363964928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (275800521510348349564551964898450698545723522893428943580321253039086392232816389283878248094930141493920719065094579966898352973808596802177335808753664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-180131117230978156541299996938731610170514772172587008629225841681765705975683819214480741797414655218908431438434549848899382273392840797499269401661952040247 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 578395615286470061985999282290715679356561177483000295887357876453426105643835356419463835748778936094258823828801228566740814735728646400879804145999363964928) * (275800521510348349564551964898450698545723522893428943580321253039086392232816389283878248094930141493920719065094579966898352973808596802177335808753664000000000000000000000 : Int) = (296447497719347428433387349224292484234550406922818539040603450764875423891809224386350659100615473264401105208219246825520517137621462126011220808551545518797698216641243229 : Int) * 578395615286470061985999282290715679356561177483000295887357876453426105643835356419463835748778936094258823828801228566740814735728646400879804145999363964928 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) + ((q11EdgeS004G034082P01LogUp - q11EdgeS004G034082P01LogDown) / q11EdgeS004G034082P01LogDown)) + ((q11EdgeS004G034082P01LogK : Rat) * L2.hi)) = N3.frac (296447497719347428433387349224292484234550406922818539040603450764875423891809224386350659100615473264401105208219246825520517137621462126011220808551545518797698216641243229) (275800521510348349564551964898450698545723522893428943580321253039086392232816389283878248094930141493920719065094579966898352973808596802177335808753664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3033805736613831845210071613882957684002958751827718379383533783429950314560980282122660729044231556433127909716040379635881882711894564823950693896290304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1181823257428 : Int) * 3033805736613831845210071613882957684002958751827718379383533783429950314560980282122660729044231556433127909716040379635881882711894564823950693896290304000000000000000000000 ≤ (3260922474554650143382639786102876660144263731273074293618584898125991247165451778321335656539315296167113373147845788285139955217751580237727262831092820843084611331686876161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213561993631352365520262347918359686142169552278636145290796693763254009444339458465193112288723517334479821960420615425111476449861389573125311715123566199332255717639847936 rfl
  have hInt115 : (3260922474554650143382639786102876660144263731273074293618584898125991247165451778321335656539315296167113373147845788285139955217751580237727262831092820843084611331686876161 : Int) * 1099511627776 < ((1181823257428 : Int)+1) * 3033805736613831845210071613882957684002958751827718379383533783429950314560980282122660729044231556433127909716040379635881882711894564823950693896290304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2820243742982479479689809265964597997860789199549082234092737089666696305116640823657467616755508039098648087755619764210770406262033175250825382181166737800667744282360152063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) + ((q11EdgeS004G034082P01LogK : Rat) * L2.lo))) = N3.frac (1181823257428) 1099511627776 := root129_rdn_cert (1181823257428 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (275800521510348349564551964898450698545723522893428943580321253039086392232816389283878248094930141493920719065094579966898352973808596802177335808753664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1181823257558 : Int)-1) * 275800521510348349564551964898450698545723522893428943580321253039086392232816389283878248094930141493920719065094579966898352973808596802177335808753664000000000000000000000 < (296447497719347428433387349224292484234550406922818539040603450764875423891809224386350659100615473264401105208219246825520517137621462126011220808551545518797698216641243229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242402477056024321635477004984158957837130806599679560597683253403473278556830317923617975701948903856663462636339715466983857323338905354712329534376724621225634134128328703 rfl
  have hInt119 : (296447497719347428433387349224292484234550406922818539040603450764875423891809224386350659100615473264401105208219246825520517137621462126011220808551545518797698216641243229 : Int) * 1099511627776 ≤ (1181823257558 : Int) * 275800521510348349564551964898450698545723522893428943580321253039086392232816389283878248094930141493920719065094579966898352973808596802177335808753664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33398044454324027929074959914291740708592716293749382982637999635613113675986071360260272392981237637257256428754864499914495650469691447465006274376939378774365865871671296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) + ((q11EdgeS004G034082P01LogUp - q11EdgeS004G034082P01LogDown) / q11EdgeS004G034082P01LogDown)) + ((q11EdgeS004G034082P01LogK : Rat) * L2.hi))) = N3.frac (1181823257558) 1099511627776 := root129_rup_cert (1181823257558 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082P01LogPositive.lo = N3.frac (295455814357) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G034082P01LogPositive.hi = N3.frac (590911628779) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1181823257428 : Int) * 274877906944 = (295455814357 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) + ((q11EdgeS004G034082P01LogK : Rat) * L2.lo))) = q11EdgeS004G034082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1181823257558 : Int) * 549755813888 = (590911628779 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082P01LogY * q11EdgeS004G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P01LogY) * q11EdgeS004G034082P01LogP6) / ((1 : Rat) - (q11EdgeS004G034082P01LogY ^ 2))))) + ((q11EdgeS004G034082P01LogUp - q11EdgeS004G034082P01LogDown) / q11EdgeS004G034082P01LogDown)) + ((q11EdgeS004G034082P01LogK : Rat) * L2.hi))) = q11EdgeS004G034082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082P01LogValue : QI := ⟨((295455814357 : Rat) / 274877906944), ((590911628779 : Rat) / 549755813888)⟩
theorem q11EdgeS004G034082P01LogValue_exact : logI q11EdgeS004G034082P01LogArgument = q11EdgeS004G034082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P01LogArgument q11EdgeS004G034082P01LogK q11EdgeS004G034082P01LogPositive q11EdgeS004G034082P01LogValue q11EdgeS004G034082P01LogK_exact q11EdgeS004G034082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P01LogArgument = N3.frac (51836728371798049648908855561442725478849) (17694200823821073154304890203372006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17694200823821073154304890203372006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17694200823821073154304890203372006249999 rfl
  have hInt7 : (0 : Int) * 17694200823821073154304890203372006250000 < (51836728371798049648908855561442725478849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51836728371798049648908855561442725478848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P01LogPositive.lo = N3.frac (295455814357) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G034082P01LogPositive.hi = N3.frac (590911628779) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G034082P01LogValue.lo = N3.frac (295455814357) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G034082P01LogValue.hi = N3.frac (590911628779) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (295455814357 : Int) * 274877906944 = (295455814357 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G034082P01LogPositive.lo = q11EdgeS004G034082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (590911628779 : Int) * 549755813888 = (590911628779 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G034082P01LogPositive.hi = q11EdgeS004G034082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P01AtanMagnitude : Rat := ((185798132060424274207 : Rat) / 131589446745000000000)
def q11EdgeS004G034082P01AtanReduced : Rat := ((131589446745000000000 : Rat) / 185798132060424274207)
def q11EdgeS004G034082P01AtanRatio : Rat := ((-31036609201272822621 : Rat) / 1137960868476697096828)
def q11EdgeS004G034082P01AtanDown : Rat := ((-14993974595 : Rat) / 549755813888)
def q11EdgeS004G034082P01AtanUp : Rat := ((-29987949189 : Rat) / 1099511627776)
def q11EdgeS004G034082P01AtanIndex : Nat := 3
theorem q11EdgeS004G034082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P01AtanArgument = q11EdgeS004G034082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P01AtanArgument = N3.frac (185798132060424274207) (131589446745000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131589446745000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131589446744999999999 rfl
  have hInt5 : (0 : Int) * 131589446745000000000 ≤ (185798132060424274207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185798132060424274207 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P01AtanMagnitude = N3.frac (185798132060424274207) (131589446745000000000) := rfl
  have hInt8 : (131589446745000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131589446745000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185798132060424274207 : Int) * 131589446745000000000 = (185798132060424274207 : Int) * 131589446745000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P01AtanArgument = q11EdgeS004G034082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P01AtanMagnitude = q11EdgeS004G034082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P01AtanMagnitude = N3.frac (185798132060424274207) (131589446745000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131589446745000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131589446744999999999 rfl
  have hInt5 : (1 : Int) * 131589446745000000000 < (185798132060424274207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54208685315424274206 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131589446745000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131589446745000000000 * (185798132060424274207 : Int) = (131589446745000000000 : Int) * 1 * (185798132060424274207 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082P01AtanMagnitude) = N3.frac (131589446745000000000) (185798132060424274207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082P01AtanReduced = N3.frac (131589446745000000000) (185798132060424274207) := rfl
  have hInt14 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131589446745000000000 : Int) * 185798132060424274207 = (131589446745000000000 : Int) * 185798132060424274207 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082P01AtanMagnitude) = q11EdgeS004G034082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082P01AtanIndex_exact : atIdx q11EdgeS004G034082P01AtanReduced = q11EdgeS004G034082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P01AtanReduced = N3.frac (131589446745000000000) (185798132060424274207) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (185798132060424274207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185798132060424274206 rfl
  have hInt12 : (1 : Int) * 185798132060424274207 ≤ (131589446745000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 866917441899575725793 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (185798132060424274207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185798132060424274206 rfl
  have hInt24 : (3 : Int) * 185798132060424274207 ≤ (131589446745000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495321177778727177379 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (185798132060424274207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185798132060424274206 rfl
  have hInt36 : (5 : Int) * 185798132060424274207 ≤ (131589446745000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123724913657878628965 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P01AtanIndex]
theorem q11EdgeS004G034082P01AtanRatio_exact : (q11EdgeS004G034082P01AtanReduced - (q11EdgeS004G034082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P01AtanReduced * ((q11EdgeS004G034082P01AtanIndex : Rat) / 4)) = q11EdgeS004G034082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P01AtanReduced = N3.frac (131589446745000000000) (185798132060424274207) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (743192528241697096828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131589446745000000000 : Int) * 4 - (3 : Int) * 185798132060424274207) * (743192528241697096828 : Int) = (-31036609201272822621 : Int) * 185798132060424274207 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P01AtanReduced - ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-31036609201272822621) (743192528241697096828) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131589446745000000000 : Int) * (3 : Int) * (185798132060424274207 : Int) = (98692085058750000000 : Int) * 185798132060424274207 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P01AtanReduced * ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (98692085058750000000) (185798132060424274207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 185798132060424274207 + (98692085058750000000 : Int) * 1) * (185798132060424274207 : Int) = (284490217119174274207 : Int) * 1 * 185798132060424274207 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P01AtanReduced * ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (284490217119174274207) (185798132060424274207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (743192528241697096828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (185798132060424274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1137960868476697096828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284490217119174274207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-31036609201272822621 : Int) * 185798132060424274207 * (1137960868476697096828 : Int) = (-31036609201272822621 : Int) * 743192528241697096828 * (284490217119174274207 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P01AtanReduced - ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P01AtanReduced * ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-31036609201272822621) (1137960868476697096828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P01AtanRatio = N3.frac (-31036609201272822621) (1137960868476697096828) := rfl
  have hInt35 : (1137960868476697096828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1137960868476697096828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-31036609201272822621 : Int) * 1137960868476697096828 = (-31036609201272822621 : Int) * 1137960868476697096828 := rfl
  have hBridge38 : ((q11EdgeS004G034082P01AtanReduced - ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P01AtanReduced * ((q11EdgeS004G034082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P01AtanDown_exact : rdn q11EdgeS004G034082P01AtanRatio = q11EdgeS004G034082P01AtanDown := by
  have hBridge1 : q11EdgeS004G034082P01AtanRatio = N3.frac (-31036609201272822621) (1137960868476697096828) := rfl
  have hInt2 : 0 < (1137960868476697096828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-29987949190 : Int) * 1137960868476697096828 ≤ (-31036609201272822621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548404827612749448424 rfl
  have hInt4 : (-31036609201272822621 : Int) * 1099511627776 < ((-29987949190 : Int)+1) * 1137960868476697096828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589556040863947648403 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P01AtanRatio) = N3.frac (-29987949190) 1099511627776 := root129_rdn_cert (-29987949190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29987949190 : Int) * 549755813888 = (-14993974595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P01AtanRatio) = q11EdgeS004G034082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P01AtanUp_exact : rup q11EdgeS004G034082P01AtanRatio = q11EdgeS004G034082P01AtanUp := by
  have hBridge1 : q11EdgeS004G034082P01AtanRatio = N3.frac (-31036609201272822621) (1137960868476697096828) := rfl
  have hInt2 : 0 < (1137960868476697096828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-29987949189 : Int)-1) * 1137960868476697096828 < (-31036609201272822621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548404827612749448423 rfl
  have hInt4 : (-31036609201272822621 : Int) * 1099511627776 ≤ (-29987949189 : Int) * 1137960868476697096828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589556040863947648404 rfl
  have hBridge5 : (rup q11EdgeS004G034082P01AtanRatio) = N3.frac (-29987949189) 1099511627776 := root129_rup_cert (-29987949189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P01AtanUp = N3.frac (-29987949189) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29987949189 : Int) * 1099511627776 = (-29987949189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P01AtanRatio) = q11EdgeS004G034082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P01AtanH0 : Rat := ((1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G034082P01AtanH1 : Rat := ((1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G034082P01AtanH2 : Rat := ((19121481500947535779430258872207430424557891793502749370459619140358688637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G034082P01AtanH3 : Rat := ((9037812611101924810090368301026110897416447769839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G034082P01AtanH4 : Rat := ((3322522630472830681715759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G034082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P01AtanP1 : Rat := ((224819274155505414025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G034082P01AtanP2 : Rat := ((50543706031808304592521769491086666700625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G034082P01AtanP3 : Rat := ((11363199303200383878495850271274860562251533498687871351265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G034082P01AtanP4 : Rat := ((2554666219429855192377508472565149696735627322868756192701551022380747223375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G034082P01AtanP5 : Rat := ((574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G034082P01AtanP6 : Rat := ((129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G034082P01AtanH6_exact : hsum (-q11EdgeS004G034082P01AtanDown ^ 2) 6 0 = q11EdgeS004G034082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge8 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (-224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P01AtanH5_exact : hsum (-q11EdgeS004G034082P01AtanDown ^ 2) 5 1 = q11EdgeS004G034082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge8 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (-224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-224819274155505414025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH6)) = q11EdgeS004G034082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P01AtanDown ^ 2) 5 0 q11EdgeS004G034082P01AtanH6 q11EdgeS004G034082P01AtanH5 q11EdgeS004G034082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b1164bf5fbe9f2b : q11EdgeS004G034082P01AtanH4 = N3.frac (3322522630472830681715759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanH4_exact : hsum (-q11EdgeS004G034082P01AtanDown ^ 2) 4 2 = q11EdgeS004G034082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge8 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (-224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P01AtanH4 = N3.frac (3322522630472830681715759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b1164bf5fbe9f2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-224819274155505414025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-224819274155505414025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH5) = N3.frac (-224819274155505414025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-224819274155505414025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322522630472830681715759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH5)) = N3.frac (3322522630472830681715759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322522630472830681715759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322522630472830681715759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH5)) = q11EdgeS004G034082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P01AtanDown ^ 2) 4 1 q11EdgeS004G034082P01AtanH5 q11EdgeS004G034082P01AtanH4 q11EdgeS004G034082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32047f5d3be5fad9 : q11EdgeS004G034082P01AtanH3 = N3.frac (9037812611101924810090368301026110897416447769839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanH3_exact : hsum (-q11EdgeS004G034082P01AtanDown ^ 2) 3 3 = q11EdgeS004G034082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge8 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (-224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P01AtanH3 = N3.frac (9037812611101924810090368301026110897416447769839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32047f5d3be5fad9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P01AtanH4 = N3.frac (3322522630472830681715759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b1164bf5fbe9f2b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-224819274155505414025 : Int) * (3322522630472830681715759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-746967126148142327847371629412898100662119975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH4) = N3.frac (-746967126148142327847371629412898100662119975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-746967126148142327847371629412898100662119975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037812611101924810090368301026110897416447769839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH4)) = N3.frac (9037812611101924810090368301026110897416447769839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037812611101924810090368301026110897416447769839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037812611101924810090368301026110897416447769839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH4)) = q11EdgeS004G034082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P01AtanDown ^ 2) 3 2 q11EdgeS004G034082P01AtanH4 q11EdgeS004G034082P01AtanH3 q11EdgeS004G034082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a609cb766c750312 : q11EdgeS004G034082P01AtanH2 = N3.frac (19121481500947535779430258872207430424557891793502749370459619140358688637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanH2_exact : hsum (-q11EdgeS004G034082P01AtanDown ^ 2) 2 4 = q11EdgeS004G034082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge8 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (-224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P01AtanH2 = N3.frac (19121481500947535779430258872207430424557891793502749370459619140358688637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a609cb766c750312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P01AtanH3 = N3.frac (9037812611101924810090368301026110897416447769839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32047f5d3be5fad9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-224819274155505414025 : Int) * (9037812611101924810090368301026110897416447769839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2031874471181407867776875604896825927316455470712432090179601602591975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH3) = N3.frac (-2031874471181407867776875604896825927316455470712432090179601602591975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2031874471181407867776875604896825927316455470712432090179601602591975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121481500947535779430258872207430424557891793502749370459619140358688637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH3)) = N3.frac (19121481500947535779430258872207430424557891793502749370459619140358688637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121481500947535779430258872207430424557891793502749370459619140358688637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121481500947535779430258872207430424557891793502749370459619140358688637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH3)) = q11EdgeS004G034082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P01AtanDown ^ 2) 2 3 q11EdgeS004G034082P01AtanH3 q11EdgeS004G034082P01AtanH2 q11EdgeS004G034082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e2537c0d9abc0c6 : q11EdgeS004G034082P01AtanH1 = N3.frac (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanH1_exact : hsum (-q11EdgeS004G034082P01AtanDown ^ 2) 1 5 = q11EdgeS004G034082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge8 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (-224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P01AtanH1 = N3.frac (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e2537c0d9abc0c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P01AtanH2 = N3.frac (19121481500947535779430258872207430424557891793502749370459619140358688637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a609cb766c750312
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-224819274155505414025 : Int) * (19121481500947535779430258872207430424557891793502749370459619140358688637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-859775518364189840719351982893107353998032607567620504280096693456215131585536400300549586785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH2) = N3.frac (-859775518364189840719351982893107353998032607567620504280096693456215131585536400300549586785) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-859775518364189840719351982893107353998032607567620504280096693456215131585536400300549586785 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH2)) = N3.frac (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH2)) = q11EdgeS004G034082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P01AtanDown ^ 2) 1 4 q11EdgeS004G034082P01AtanH2 q11EdgeS004G034082P01AtanH1 q11EdgeS004G034082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac1df59cdcc0debe : q11EdgeS004G034082P01AtanH0 = N3.frac (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanH0_exact : hsum (-q11EdgeS004G034082P01AtanDown ^ 2) 0 6 = q11EdgeS004G034082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge8 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (-224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P01AtanH0 = N3.frac (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac1df59cdcc0debe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P01AtanH1 = N3.frac (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e2537c0d9abc0c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-224819274155505414025 : Int) * (1926534776425894517320413515693538683557036126237693277377620729114874865553289334909481646047391 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-433122150071408508226225328624897410670338167496420916567191974826522907624969104340222988106415243480872042226058775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH1) = N3.frac (-433122150071408508226225328624897410670338167496420916567191974826522907624969104340222988106415243480872042226058775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-433122150071408508226225328624897410670338167496420916567191974826522907624969104340222988106415243480872042226058775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH1)) = N3.frac (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P01AtanDown ^ 2)) * q11EdgeS004G034082P01AtanH1)) = q11EdgeS004G034082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P01AtanDown ^ 2) 0 5 q11EdgeS004G034082P01AtanH1 q11EdgeS004G034082P01AtanH0 q11EdgeS004G034082P01AtanH1_exact hBridge33
theorem q11EdgeS004G034082P01AtanP0_exact : (q11EdgeS004G034082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca4255aca2e828fd : q11EdgeS004G034082P01AtanP1 = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanP1_exact : (q11EdgeS004G034082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P01AtanP1 = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca4255aca2e828fd
  have hBridge2 : q11EdgeS004G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge10 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (224819274155505414025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01AtanP0 * (q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224819274155505414025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (224819274155505414025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P01AtanP0 * (q11EdgeS004G034082P01AtanDown ^ 2)) = q11EdgeS004G034082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01AtanDown ^ 2) 0 q11EdgeS004G034082P01AtanP0 q11EdgeS004G034082P01AtanP1 q11EdgeS004G034082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6b955509529ccb6a : q11EdgeS004G034082P01AtanP2 = N3.frac (50543706031808304592521769491086666700625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanP2_exact : (q11EdgeS004G034082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P01AtanP2 = N3.frac (50543706031808304592521769491086666700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b955509529ccb6a
  have hBridge2 : q11EdgeS004G034082P01AtanP1 = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca4255aca2e828fd
  have hBridge3 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge10 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224819274155505414025 : Int) * (224819274155505414025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (50543706031808304592521769491086666700625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01AtanP1 * (q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (50543706031808304592521769491086666700625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50543706031808304592521769491086666700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (50543706031808304592521769491086666700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P01AtanP1 * (q11EdgeS004G034082P01AtanDown ^ 2)) = q11EdgeS004G034082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01AtanDown ^ 2) 1 q11EdgeS004G034082P01AtanP1 q11EdgeS004G034082P01AtanP2 q11EdgeS004G034082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52ae853776d1abe8 : q11EdgeS004G034082P01AtanP3 = N3.frac (11363199303200383878495850271274860562251533498687871351265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanP3_exact : (q11EdgeS004G034082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P01AtanP3 = N3.frac (11363199303200383878495850271274860562251533498687871351265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52ae853776d1abe8
  have hBridge2 : q11EdgeS004G034082P01AtanP2 = N3.frac (50543706031808304592521769491086666700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b955509529ccb6a
  have hBridge3 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge10 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50543706031808304592521769491086666700625 : Int) * (224819274155505414025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11363199303200383878495850271274860562251533498687871351265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01AtanP2 * (q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (11363199303200383878495850271274860562251533498687871351265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11363199303200383878495850271274860562251533498687871351265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11363199303200383878495850271274860562251533498687871351265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P01AtanP2 * (q11EdgeS004G034082P01AtanDown ^ 2)) = q11EdgeS004G034082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01AtanDown ^ 2) 2 q11EdgeS004G034082P01AtanP2 q11EdgeS004G034082P01AtanP3 q11EdgeS004G034082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f28360fd2e8b1eb : q11EdgeS004G034082P01AtanP4 = N3.frac (2554666219429855192377508472565149696735627322868756192701551022380747223375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanP4_exact : (q11EdgeS004G034082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P01AtanP4 = N3.frac (2554666219429855192377508472565149696735627322868756192701551022380747223375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f28360fd2e8b1eb
  have hBridge2 : q11EdgeS004G034082P01AtanP3 = N3.frac (11363199303200383878495850271274860562251533498687871351265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52ae853776d1abe8
  have hBridge3 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge10 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11363199303200383878495850271274860562251533498687871351265625 : Int) * (224819274155505414025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2554666219429855192377508472565149696735627322868756192701551022380747223375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01AtanP3 * (q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (2554666219429855192377508472565149696735627322868756192701551022380747223375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2554666219429855192377508472565149696735627322868756192701551022380747223375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2554666219429855192377508472565149696735627322868756192701551022380747223375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P01AtanP3 * (q11EdgeS004G034082P01AtanDown ^ 2)) = q11EdgeS004G034082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01AtanDown ^ 2) 3 q11EdgeS004G034082P01AtanP3 q11EdgeS004G034082P01AtanP4 q11EdgeS004G034082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_50ec8a15051490db : q11EdgeS004G034082P01AtanP5 = N3.frac (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanP5_exact : (q11EdgeS004G034082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P01AtanP5 = N3.frac (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_50ec8a15051490db
  have hBridge2 : q11EdgeS004G034082P01AtanP4 = N3.frac (2554666219429855192377508472565149696735627322868756192701551022380747223375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f28360fd2e8b1eb
  have hBridge3 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge10 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2554666219429855192377508472565149696735627322868756192701551022380747223375390625 : Int) * (224819274155505414025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01AtanP4 * (q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P01AtanP4 * (q11EdgeS004G034082P01AtanDown ^ 2)) = q11EdgeS004G034082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01AtanDown ^ 2) 4 q11EdgeS004G034082P01AtanP4 q11EdgeS004G034082P01AtanP5 q11EdgeS004G034082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_33c2cfac964a6246 : q11EdgeS004G034082P01AtanP6 = N3.frac (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanP6_exact : (q11EdgeS004G034082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P01AtanP6 = N3.frac (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33c2cfac964a6246
  have hBridge2 : q11EdgeS004G034082P01AtanP5 = N3.frac (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_50ec8a15051490db
  have hBridge3 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14993974595 : Int) * (-14993974595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (224819274155505414025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P01AtanDown ^ 2) = (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanDown) := pow_two q11EdgeS004G034082P01AtanDown
  have hBridge10 : (q11EdgeS004G034082P01AtanDown ^ 2) = N3.frac (224819274155505414025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (574338205161809166423562919867406351645612862038894282336975082008434717331751287938765527136728515625 : Int) * (224819274155505414025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P01AtanP5 * (q11EdgeS004G034082P01AtanDown ^ 2)) = N3.frac (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P01AtanP5 * (q11EdgeS004G034082P01AtanDown ^ 2)) = q11EdgeS004G034082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P01AtanDown ^ 2) 5 q11EdgeS004G034082P01AtanP5 q11EdgeS004G034082P01AtanP6 q11EdgeS004G034082P01AtanP5_exact hBridge19
def q11EdgeS004G034082P01AtanSeries : QI := ⟨((-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255 : Rat) / (9009 * 2 ^ 507)), ((-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G034082P01AtanShifted : QI := ⟨((1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G034082P01AtanPositive : QI := ⟨((1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G034082P01AtanValue : QI := ⟨((524776195711 : Rat) / 549755813888), ((4099814029 : Rat) / 4294967296)⟩
private theorem root158SharedFracBridge_74c3b536fdc4e049 : q11EdgeS004G034082P01AtanSeries.lo = N3.frac (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94faa2253b2c3426 : q11EdgeS004G034082P01AtanSeries.hi = N3.frac (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanSeries_exact : atser q11EdgeS004G034082P01AtanRatio = q11EdgeS004G034082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P01AtanRatio q11EdgeS004G034082P01AtanDown q11EdgeS004G034082P01AtanUp q11EdgeS004G034082P01AtanH0 q11EdgeS004G034082P01AtanP6 q11EdgeS004G034082P01AtanSeries
    q11EdgeS004G034082P01AtanDown_exact q11EdgeS004G034082P01AtanUp_exact q11EdgeS004G034082P01AtanH0_exact q11EdgeS004G034082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P01AtanDown = N3.frac (-14993974595) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082P01AtanUp = N3.frac (-29987949189) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P01AtanH0 = N3.frac (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac1df59cdcc0debe
  have hBridge7 : q11EdgeS004G034082P01AtanP6 = N3.frac (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33c2cfac964a6246
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14993974595 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14993974594 rfl
  have hBridge11 : q11EdgeS004G034082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-14993974595 : Int) * (1747124656672416533514773761192944662072226257956187069700275517090279729101819315933105313948549363257574692583861844457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-26196342716444310740778483832499609156351820566886985546153425367752142579596160991381259796804048289787501381917359402778099569915 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanH0) = N3.frac (-26196342716444310740778483832499609156351820566886985546153425367752142579596160991381259796804048289787501381917359402778099569915) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082P01AtanDown) = N3.frac (14993974595) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14993974595) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14993974595 : Int) * (129122298404253689705953118680646752609574311744212140503973222321243309720749510963816049576351325762704496856289306640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1936056461921388863386074081758637326797207184057326973007144992045009114766634711750131811601072291280560224355459229739696044921875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082P01AtanDown) * q11EdgeS004G034082P01AtanP6) = N3.frac (1936056461921388863386074081758637326797207184057326973007144992045009114766634711750131811601072291280560224355459229739696044921875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1936056461921388863386074081758637326797207184057326973007144992045009114766634711750131811601072291280560224355459229739696044921875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1936056461921388863386074081758637326797207184057326973007144992045009114766634711750131811601072291280560224355459229739696044921875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082P01AtanDown) * q11EdgeS004G034082P01AtanP6) / (13 : Rat)) = N3.frac (1936056461921388863386074081758637326797207184057326973007144992045009114766634711750131811601072291280560224355459229739696044921875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-26196342716444310740778483832499609156351820566886985546153425367752142579596160991381259796804048289787501381917359402778099569915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1936056461921388863386074081758637326797207184057326973007144992045009114766634711750131811601072291280560224355459229739696044921875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanH0) - (((-q11EdgeS004G034082P01AtanDown) * q11EdgeS004G034082P01AtanP6) / (13 : Rat))) = N3.frac (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-26196342716444310740778483832499609156351820566886985546153425367752142579596160991381259796804048289787501381917359402778099569915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1936056461921388863386074081758637326797207184057326973007144992045009114766634711750131811601072291280560224355459229739696044921875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-102925664040495268810180232168061038125391773909446618551517839108363620170396906336244246213527718133585478912926527996372669778515950915870867202675599505 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanH0) + (((-q11EdgeS004G034082P01AtanDown) * q11EdgeS004G034082P01AtanP6) / (13 : Rat))) = N3.frac (-102925664040495268810180232168061038125391773909446618551517839108363620170396906336244246213527718133585478912926527996372669778515950915870867202675599505) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-29987949189 : Int) * 549755813888 - (-14993974595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G034082P01AtanUp - q11EdgeS004G034082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-102925664040495268810180232168061038125391773909446618551517839108363620170396906336244246213527718133585478912926527996372669778515950915870867202675599505 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanH0) + (((-q11EdgeS004G034082P01AtanDown) * q11EdgeS004G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P01AtanUp - q11EdgeS004G034082P01AtanDown)) = N3.frac (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082P01AtanSeries.lo = N3.frac (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74c3b536fdc4e049
  have hBridge53 : q11EdgeS004G034082P01AtanSeries.hi = N3.frac (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94faa2253b2c3426
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanH0) - (((-q11EdgeS004G034082P01AtanDown) * q11EdgeS004G034082P01AtanP6) / (13 : Rat))) = q11EdgeS004G034082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082P01AtanDown * q11EdgeS004G034082P01AtanH0) + (((-q11EdgeS004G034082P01AtanDown) * q11EdgeS004G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P01AtanUp - q11EdgeS004G034082P01AtanDown)) = q11EdgeS004G034082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_34987795f41190b2 : q11EdgeS004G034082P01AtanShifted.lo = N3.frac (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c6f5d64756ab324 : q11EdgeS004G034082P01AtanShifted.hi = N3.frac (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanShifted_exact : atanS q11EdgeS004G034082P01AtanReduced = q11EdgeS004G034082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P01AtanReduced q11EdgeS004G034082P01AtanRatio q11EdgeS004G034082P01AtanIndex q11EdgeS004G034082P01AtanSeries q11EdgeS004G034082P01AtanShifted
    q11EdgeS004G034082P01AtanIndex_exact q11EdgeS004G034082P01AtanRatio_exact q11EdgeS004G034082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P01AtanSeries.lo = N3.frac (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74c3b536fdc4e049
  have hBridge9 : q11EdgeS004G034082P01AtanSeries.hi = N3.frac (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94faa2253b2c3426
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-102925664040495268812863606424284083090044872586764089886458768265467075354984809295218628846594273844071161603805614192087526249472617408290085920937318255 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P01AtanSeries.lo) = N3.frac (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-102925664037062183765039024402861232285156588942590036438814137314163163011062803065366894105170316072733550303529691958473163886711130259999931147704363153 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P01AtanSeries.hi) = N3.frac (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P01AtanShifted.lo = N3.frac (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34987795f41190b2
  have hBridge21 : q11EdgeS004G034082P01AtanShifted.hi = N3.frac (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c6f5d64756ab324
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P01AtanSeries.lo) = q11EdgeS004G034082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P01AtanSeries.hi) = q11EdgeS004G034082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3fd13ede05773684 : q11EdgeS004G034082P01AtanPositive.lo = N3.frac (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c83f12077f82d176 : q11EdgeS004G034082P01AtanPositive.hi = N3.frac (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P01AtanPositive_exact : atanP q11EdgeS004G034082P01AtanMagnitude = q11EdgeS004G034082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P01AtanMagnitude q11EdgeS004G034082P01AtanReduced q11EdgeS004G034082P01AtanShifted q11EdgeS004G034082P01AtanPositive
    q11EdgeS004G034082P01AtanReduced_exact q11EdgeS004G034082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P01AtanMagnitude = N3.frac (185798132060424274207) (131589446745000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131589446745000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131589446744999999999 rfl
  have hInt7 : (1 : Int) * 131589446745000000000 < (185798132060424274207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54208685315424274206 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082P01AtanShifted.lo = N3.frac (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34987795f41190b2
  have hBridge24 : q11EdgeS004G034082P01AtanShifted.hi = N3.frac (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c6f5d64756ab324
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1109175140096064357589046250649632387496218816972627609264074980263066056525317089827540645668753263379211696049814969191548766042710027266188811606799454806122048859135803 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P01AtanShifted.hi) = N3.frac (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1109175140094427335069172012183512858442255282918133613089633854317029448500698825325227733862162419680876828584899825575711086349327501202606116756329219012641065173524677 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P01AtanShifted.lo) = N3.frac (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082P01AtanPositive.lo = N3.frac (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fd13ede05773684
  have hBridge46 : q11EdgeS004G034082P01AtanPositive.hi = N3.frac (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c83f12077f82d176
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P01AtanShifted.hi) = q11EdgeS004G034082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P01AtanShifted.lo) = q11EdgeS004G034082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082P01AtanValue_exact : atanI q11EdgeS004G034082P01AtanArgument = q11EdgeS004G034082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P01AtanArgument q11EdgeS004G034082P01AtanMagnitude q11EdgeS004G034082P01AtanPositive q11EdgeS004G034082P01AtanValue
    q11EdgeS004G034082P01AtanMagnitude_exact q11EdgeS004G034082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P01AtanArgument = N3.frac (185798132060424274207) (131589446745000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131589446745000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131589446744999999999 rfl
  have hInt7 : (0 : Int) * 131589446745000000000 ≤ (185798132060424274207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185798132060424274207 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P01AtanPositive.lo = N3.frac (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fd13ede05773684
  have hBridge10 : q11EdgeS004G034082P01AtanPositive.hi = N3.frac (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c83f12077f82d176
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1049552391422 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45205570812094354420502574208096364298983744920355127831564317027039505888888605041533672531163130537440938869648427071075328811389326261413693968179497478395831204708352 rfl
  have hInt13 : (1718140897313664271558044646306593010078174837071797019384335948285837404678870123625658322556330641831564283686251082372199917485089300786436160558558814742643200131604677 : Int) * 1099511627776 < ((1049552391422 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1754719721334899182380573230157128291604319977784843278446204966125918829792856577144951939148772816226007433768607717931490483213871996127345870549196502521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P01AtanPositive.lo) = N3.frac (1049552391422) 1099511627776 := root129_rdn_cert (1049552391422 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1049552391424 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45205584093188003529569653712353469025866283094890776597300008025328462773740966498792840596131579295111746720367890626567492399711611680187564836815546286329696782123007 rfl
  have hInt17 : (1718140897315301294086918511233447506816143750148117138838293592845400004734877234543736026041330211440831579209565905721854839041663107575031684469155357148067981639802683 : Int) * 1099511627776 ≤ (1049552391424 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1754719708053805533271506150652871186877437439610307629680469275127629872908004215687692771083804367468336625917888254375998319625549710708571999680560453713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G034082P01AtanPositive.hi) = N3.frac (1049552391424) 1099511627776 := root129_rup_cert (1049552391424 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P01AtanValue.lo = N3.frac (524776195711) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G034082P01AtanValue.hi = N3.frac (4099814029) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1049552391422 : Int) * 549755813888 = (524776195711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P01AtanPositive.lo) = q11EdgeS004G034082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1049552391424 : Int) * 4294967296 = (4099814029 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P01AtanPositive.hi) = q11EdgeS004G034082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P01 : EV := ⟨⟨((327869764639 : Rat) / 1099511627776), ((327869764733 : Rat) / 1099511627776)⟩, ⟨((295455814357 : Rat) / 549755813888), ((590911628779 : Rat) / 1099511627776)⟩, ⟨((524776195711 : Rat) / 549755813888), ((4099814029 : Rat) / 4294967296)⟩⟩
theorem q11EdgeS004G034082P01AtU_exact : edge q11EdgeS004G034082P01U q11EdgeS004G034082Y = q11EdgeS004G034082P01 := by
  refine q11Edge082_exact q11EdgeS004G034082P01U q11EdgeS004G034082Y q11EdgeS004G034082P01LogArgument q11EdgeS004G034082P01AtanArgument q11EdgeS004G034082P01LogValue q11EdgeS004G034082P01AtanValue q11EdgeS004G034082P01
    q11EdgeS004G034082P01LogArgument_exact q11EdgeS004G034082P01AtanArgument_exact q11EdgeS004G034082P01LogValue_exact q11EdgeS004G034082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P01U = N3.frac (185798132060424274207) (133019550532322402500) := rfl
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
  have hInt17 : 0 < (133019550532322402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133019550532322402499 rfl
  have hInt18 : (0 : Int) * 133019550532322402500 ≤ (185798132060424274207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185798132060424274207 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P01LogValue.lo = N3.frac (295455814357) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G034082P01LogValue.hi = N3.frac (590911628779) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (295455814357 : Int) * (549755813888 : Int) = (295455814357 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.lo) = N3.frac (295455814357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (590911628779 : Int) * (1099511627776 : Int) = (590911628779 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.hi) = N3.frac (590911628779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P01AtanValue.lo = N3.frac (524776195711) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G034082P01AtanValue.hi = N3.frac (4099814029) (4294967296) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((295455814357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-254299999531 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.lo) - (1 : Rat)) = N3.frac (-254299999531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (185798132060424274207 : Int) * (-254299999531 : Int) * (73128271265912846037203025920000 : Int) = (-47248464895826568994501115396917 : Int) * 133019550532322402500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.lo) - (1 : Rat))) = N3.frac (-47248464895826568994501115396917) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (524776195711 : Int) * (228525847705977643866259456 : Int) = (215796903932988537220921875 : Int) * 53207820212928961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.lo) = N3.frac (215796903932988537220921875) (228525847705977643866259456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-47248464895826568994501115396917 : Int) * 228525847705977643866259456 + (215796903932988537220921875 : Int) * 73128271265912846037203025920000) * (73128271265912846037203025920000 : Int) = (21806544362729762916193884603083 : Int) * 73128271265912846037203025920000 * 228525847705977643866259456 := rfl
  have hBridge57 : ((q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.lo)) = N3.frac (21806544362729762916193884603083) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((590911628779 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-508599998997 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.hi) - (1 : Rat)) = N3.frac (-508599998997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (185798132060424274207 : Int) * (-508599998997 : Int) * (146256542531825692074406051840000 : Int) = (-94496929779576259405074652970379 : Int) * 133019550532322402500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.hi) - (1 : Rat))) = N3.frac (-94496929779576259405074652970379) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1785358185202950342705152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (4099814029 : Int) * (1785358185202950342705152 : Int) = (1685913311979685580015625 : Int) * 53207820212928961 * 4294967296 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.hi) = N3.frac (1685913311979685580015625) (1785358185202950342705152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1785358185202950342705152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-94496929779576259405074652970379 : Int) * 1785358185202950342705152 + (1685913311979685580015625 : Int) * 146256542531825692074406051840000) * (146256542531825692074406051840000 : Int) = (43613088737799583309805347029621 : Int) * 146256542531825692074406051840000 * 1785358185202950342705152 := rfl
  have hBridge77 : ((q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.hi)) = N3.frac (43613088737799583309805347029621) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73128271265912846037203025920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (327869764639 : Int) * 73128271265912846037203025920000 ≤ (21806544362729762916193884603083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22766797082498784103476555153408 rfl
  have hInt80 : (21806544362729762916193884603083 : Int) * 1099511627776 < ((327869764639 : Int)+1) * 73128271265912846037203025920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50361474183414061933726470766591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.lo))) = N3.frac (327869764639) 1099511627776 := root129_rdn_cert (327869764639 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (146256542531825692074406051840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((327869764733 : Int)-1) * 146256542531825692074406051840000 < (43613088737799583309805347029621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11711822550009558829356491472895 rfl
  have hInt84 : (43613088737799583309805347029621 : Int) * 1099511627776 ≤ (327869764733 : Int) * 146256542531825692074406051840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134544719981816133245049560367104 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.hi))) = N3.frac (327869764733) 1099511627776 := root129_rup_cert (327869764733 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P01.g.lo = N3.frac (327869764639) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (327869764639 : Int) * 1099511627776 = (327869764639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.lo))) = q11EdgeS004G034082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P01.g.hi = N3.frac (327869764733) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (327869764733 : Int) * 1099511627776 = (327869764733 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P01AtanValue.hi))) = q11EdgeS004G034082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P01.l.lo = N3.frac (295455814357) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (295455814357 : Int) * 549755813888 = (295455814357 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.lo) = q11EdgeS004G034082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P01.l.hi = N3.frac (590911628779) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (590911628779 : Int) * 1099511627776 = (590911628779 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P01LogValue.hi) = q11EdgeS004G034082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P01.a.lo = N3.frac (524776195711) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (524776195711 : Int) * 549755813888 = (524776195711 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G034082P01AtanValue.lo = q11EdgeS004G034082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P01.a.hi = N3.frac (4099814029) (4294967296) := rfl
  have hInt112 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (4099814029 : Int) * 4294967296 = (4099814029 : Int) * 4294967296 := rfl
  have hBridge115 : q11EdgeS004G034082P01AtanValue.hi = q11EdgeS004G034082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P01_exact : edge (q11EdgeS004G034082X - pinnedEdge 1) q11EdgeS004G034082Y = q11EdgeS004G034082P01 := by
  rw [q11EdgeS004G034082P01U_exact]
  exact q11EdgeS004G034082P01AtU_exact

end Li2Lean.P0.Q11Data
end
