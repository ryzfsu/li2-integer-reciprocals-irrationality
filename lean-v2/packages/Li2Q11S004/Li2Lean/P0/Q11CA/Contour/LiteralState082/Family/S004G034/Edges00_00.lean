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
def q11EdgeS004G034082P00U : Rat := ((404851151753929149039 : Rat) / 266039101064644805000)
def q11EdgeS004G034082P00LogArgument : Rat := ((233167585055103733470288549548670674623521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082P00AtanArgument : Rat := ((134950383917976383013 : Rat) / 87726297830000000000)
theorem q11EdgeS004G034082P00U_exact : q11EdgeS004G034082X - pinnedEdge 0 = q11EdgeS004G034082P00U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (8 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (404851151753929149039 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 0) = N3.frac (404851151753929149039) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P00U = N3.frac (404851151753929149039) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (404851151753929149039 : Int) * 266039101064644805000 = (404851151753929149039 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 0) = q11EdgeS004G034082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P00LogArgument_exact : q11EdgeS004G034082P00U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P00LogArgument := by
  have hBridge1 : q11EdgeS004G034082P00U = N3.frac (404851151753929149039) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404851151753929149039 : Int) * (404851151753929149039 : Int) * (70776803295284292617219560813488025000000 : Int) = (163904455076482969090188549548670674623521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082P00U * q11EdgeS004G034082P00U) = N3.frac (163904455076482969090188549548670674623521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00U ^ 2) = (q11EdgeS004G034082P00U * q11EdgeS004G034082P00U) := pow_two q11EdgeS004G034082P00U
  have hBridge8 : (q11EdgeS004G034082P00U ^ 2) = N3.frac (163904455076482969090188549548670674623521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((163904455076482969090188549548670674623521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (233167585055103733470288549548670674623521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P00U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (233167585055103733470288549548670674623521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P00LogArgument = N3.frac (233167585055103733470288549548670674623521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233167585055103733470288549548670674623521 : Int) * 70776803295284292617219560813488025000000 = (233167585055103733470288549548670674623521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082P00U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P00AtanArgument_exact : q11EdgeS004G034082P00U / q11EdgeS004G034082Y = q11EdgeS004G034082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P00U = N3.frac (404851151753929149039) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (404851151753929149039 : Int) * 53207820212928961 * (87726297830000000000 : Int) = (134950383917976383013 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P00U / q11EdgeS004G034082Y) = N3.frac (134950383917976383013) (87726297830000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P00AtanArgument = N3.frac (134950383917976383013) (87726297830000000000) := rfl
  have hInt10 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (134950383917976383013 : Int) * 87726297830000000000 = (134950383917976383013 : Int) * 87726297830000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P00U / q11EdgeS004G034082Y) = q11EdgeS004G034082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P00LogK : Int := 2
def q11EdgeS004G034082P00LogDown : Rat := ((905559657445 : Rat) / 1099511627776)
def q11EdgeS004G034082P00LogUp : Rat := ((452779828723 : Rat) / 549755813888)
def q11EdgeS004G034082P00LogY : Rat := ((-193951970331 : Rat) / 2005071285221)
theorem q11EdgeS004G034082P00LogK_exact : logRed q11EdgeS004G034082P00LogArgument = q11EdgeS004G034082P00LogK := by
  have hBridge1 : q11EdgeS004G034082P00LogArgument = N3.frac (233167585055103733470288549548670674623521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-27322888418636437106308489589905137681119 : Int) * 233167585055103733470288549548670674623521 + (90012710558912651510894925995637548849131 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P00LogArgument.num = (233167585055103733470288549548670674623521 : Int) ∧ q11EdgeS004G034082P00LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (-27322888418636437106308489589905137681119) (90012710558912651510894925995637548849131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 233167585055103733470288549548670674623521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (233167585055103733470288549548670674623521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 233167585055103733470288549548670674623521 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (233167585055103733470288549548670674623521 : Int) * 1 * (283107213181137170468878243253952100000000 : Int) = (233167585055103733470288549548670674623521 : Int) * 70776803295284292617219560813488025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P00LogArgument / pow2z (2 : Int)) = N3.frac (233167585055103733470288549548670674623521) (283107213181137170468878243253952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (233167585055103733470288549548670674623521 : Int) * 3 ≤ (4 : Int) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 432926097559237481464647324369796376129437 rfl
  have hBridge42 : (q11EdgeS004G034082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (283107213181137170468878243253952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283107213181137170468878243253952099999999 rfl
  have hInt45 : (2 : Int) * 283107213181137170468878243253952100000000 ≤ (233167585055103733470288549548670674623521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133288328803036859473109162138107823870563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 233167585055103733470288549548670674623521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G034082P00LogDown_exact : rdn (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK) = q11EdgeS004G034082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogArgument = N3.frac (233167585055103733470288549548670674623521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283107213181137170468878243253952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233167585055103733470288549548670674623521 : Int) * 1 * (283107213181137170468878243253952100000000 : Int) = (233167585055103733470288549548670674623521 : Int) * 70776803295284292617219560813488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK) = N3.frac (233167585055103733470288549548670674623521) (283107213181137170468878243253952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (283107213181137170468878243253952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (905559657445 : Int) * 283107213181137170468878243253952100000000 ≤ (233167585055103733470288549548670674623521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16871819097864452210677773825246186519296 rfl
  have hInt18 : (233167585055103733470288549548670674623521 : Int) * 1099511627776 < ((905559657445 : Int)+1) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266235394083272718258200469428705913480703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK)) = N3.frac (905559657445) 1099511627776 := root129_rdn_cert (905559657445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P00LogDown = N3.frac (905559657445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (905559657445 : Int) * 1099511627776 = (905559657445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK)) = q11EdgeS004G034082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P00LogUp_exact : rup (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK) = q11EdgeS004G034082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogArgument = N3.frac (233167585055103733470288549548670674623521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283107213181137170468878243253952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233167585055103733470288549548670674623521 : Int) * 1 * (283107213181137170468878243253952100000000 : Int) = (233167585055103733470288549548670674623521 : Int) * 70776803295284292617219560813488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK) = N3.frac (233167585055103733470288549548670674623521) (283107213181137170468878243253952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (283107213181137170468878243253952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((905559657446 : Int)-1) * 283107213181137170468878243253952100000000 < (233167585055103733470288549548670674623521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16871819097864452210677773825246186519295 rfl
  have hInt18 : (233167585055103733470288549548670674623521 : Int) * 1099511627776 ≤ (905559657446 : Int) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266235394083272718258200469428705913480704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK)) = N3.frac (905559657446) 1099511627776 := root129_rup_cert (905559657446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P00LogUp = N3.frac (452779828723) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (905559657446 : Int) * 549755813888 = (452779828723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P00LogArgument / pow2z q11EdgeS004G034082P00LogK)) = q11EdgeS004G034082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P00LogY_exact : logCoordinate q11EdgeS004G034082P00LogDown = q11EdgeS004G034082P00LogY := by
  have hBridge1 : q11EdgeS004G034082P00LogDown = N3.frac (905559657445) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((905559657445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-193951970331 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P00LogDown - (1 : Rat)) = N3.frac (-193951970331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((905559657445 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2005071285221 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P00LogDown + (1 : Rat)) = N3.frac (2005071285221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-193951970331 : Int) * 1099511627776 * (2005071285221 : Int) = (-193951970331 : Int) * 1099511627776 * (2005071285221 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P00LogDown - (1 : Rat)) / (q11EdgeS004G034082P00LogDown + (1 : Rat))) = N3.frac (-193951970331) (2005071285221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P00LogDown = ((q11EdgeS004G034082P00LogDown - (1 : Rat)) / (q11EdgeS004G034082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P00LogDown = N3.frac (-193951970331) (2005071285221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt23 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-193951970331 : Int) * 2005071285221 = (-193951970331 : Int) * 2005071285221 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P00LogDown = q11EdgeS004G034082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P00LogH0 : Rat := ((57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556 : Rat) / 57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055)
def q11EdgeS004G034082P00LogH1 : Rat := ((14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623 : Rat) / 43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565)
def q11EdgeS004G034082P00LogH2 : Rat := ((719590899781410475692604396023823217063206901213876176155254934538900270496 : Rat) / 3573893398566901289093012145541041931934018802408320444820832271853744852655)
def q11EdgeS004G034082P00LogH3 : Rat := ((179095685562131246142037318549605936589375560705991 : Rat) / 1244543253917675879318464246466577764316925095712637)
def q11EdgeS004G034082P00LogH4 : Rat := ((44561975748153214001453300 : Rat) / 398010775022961480568865259)
def q11EdgeS004G034082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P00LogP1 : Rat := ((37617366795277104249561 : Rat) / 4020310858817792733018841)
def q11EdgeS004G034082P00LogP2 : Rat := ((1415066284610416436417455496219114764968692721 : Rat) / 16162899401528258172967068135929581354765260983281)
def q11EdgeS004G034082P00LogP3 : Rat := ((53231067467820019647288261031720334680628443447273983683111908145481 : Rat) / 64979879973943659801691129918928035126073069134696735360378768579158997321)
def q11EdgeS004G034082P00LogP4 : Rat := ((2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841 : Rat) / 261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961)
def q11EdgeS004G034082P00LogP5 : Rat := ((75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801 : Rat) / 1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201)
def q11EdgeS004G034082P00LogP6 : Rat := ((2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361 : Rat) / 4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041)
theorem q11EdgeS004G034082P00LogH6_exact : hsum (q11EdgeS004G034082P00LogY ^ 2) 6 0 = q11EdgeS004G034082P00LogH6 := by
  have hBridge1 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt2 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge6 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge8 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P00LogH5_exact : hsum (q11EdgeS004G034082P00LogY ^ 2) 5 1 = q11EdgeS004G034082P00LogH5 := by
  have hBridge1 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt2 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge6 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge8 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37617366795277104249561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4020310858817792733018841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH6)) = q11EdgeS004G034082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 5 0 q11EdgeS004G034082P00LogH6 q11EdgeS004G034082P00LogH5 q11EdgeS004G034082P00LogH6_exact hBridge32
theorem q11EdgeS004G034082P00LogH4_exact : hsum (q11EdgeS004G034082P00LogY ^ 2) 4 2 = q11EdgeS004G034082P00LogH4 := by
  have hBridge1 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt2 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge6 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge8 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogH4 = N3.frac (44561975748153214001453300) (398010775022961480568865259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44223419446995720063207251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37617366795277104249561 : Int) * (1 : Int) * (44223419446995720063207251 : Int) = (37617366795277104249561 : Int) * 4020310858817792733018841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH5) = N3.frac (37617366795277104249561) (44223419446995720063207251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44223419446995720063207251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398010775022961480568865259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44223419446995720063207251 + (37617366795277104249561 : Int) * 9) * (398010775022961480568865259 : Int) = (44561975748153214001453300 : Int) * 9 * 44223419446995720063207251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH5)) = N3.frac (44561975748153214001453300) (398010775022961480568865259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398010775022961480568865259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398010775022961480568865259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44561975748153214001453300 : Int) * 398010775022961480568865259 = (44561975748153214001453300 : Int) * 398010775022961480568865259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH5)) = q11EdgeS004G034082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 4 1 q11EdgeS004G034082P00LogH5 q11EdgeS004G034082P00LogH4 q11EdgeS004G034082P00LogH5_exact hBridge32
theorem q11EdgeS004G034082P00LogH3_exact : hsum (q11EdgeS004G034082P00LogY ^ 2) 3 3 = q11EdgeS004G034082P00LogH3 := by
  have hBridge1 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt2 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge6 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge8 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogH3 = N3.frac (179095685562131246142037318549605936589375560705991) (1244543253917675879318464246466577764316925095712637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P00LogH4 = N3.frac (44561975748153214001453300) (398010775022961480568865259) := rfl
  have hInt19 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398010775022961480568865259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177791893416810839902637749495225394902417870816091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37617366795277104249561 : Int) * (44561975748153214001453300 : Int) * (177791893416810839902637749495225394902417870816091 : Int) = (186256020760058034199938436340077383851098555700 : Int) * 4020310858817792733018841 * 398010775022961480568865259 := rfl
  have hBridge23 : ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH4) = N3.frac (186256020760058034199938436340077383851098555700) (177791893416810839902637749495225394902417870816091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177791893416810839902637749495225394902417870816091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1244543253917675879318464246466577764316925095712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177791893416810839902637749495225394902417870816091 + (186256020760058034199938436340077383851098555700 : Int) * 7) * (1244543253917675879318464246466577764316925095712637 : Int) = (179095685562131246142037318549605936589375560705991 : Int) * 7 * 177791893416810839902637749495225394902417870816091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH4)) = N3.frac (179095685562131246142037318549605936589375560705991) (1244543253917675879318464246466577764316925095712637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1244543253917675879318464246466577764316925095712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1244543253917675879318464246466577764316925095712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179095685562131246142037318549605936589375560705991 : Int) * 1244543253917675879318464246466577764316925095712637 = (179095685562131246142037318549605936589375560705991 : Int) * 1244543253917675879318464246466577764316925095712637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH4)) = q11EdgeS004G034082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 3 2 q11EdgeS004G034082P00LogH4 q11EdgeS004G034082P00LogH3 q11EdgeS004G034082P00LogH4_exact hBridge32
theorem q11EdgeS004G034082P00LogH2_exact : hsum (q11EdgeS004G034082P00LogY ^ 2) 2 4 = q11EdgeS004G034082P00LogH2 := by
  have hBridge1 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt2 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge6 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge8 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogH2 = N3.frac (719590899781410475692604396023823217063206901213876176155254934538900270496) (3573893398566901289093012145541041931934018802408320444820832271853744852655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P00LogH3 = N3.frac (179095685562131246142037318549605936589375560705991) (1244543253917675879318464246466577764316925095712637) := rfl
  have hInt19 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1244543253917675879318464246466577764316925095712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (714778679713380257818602429108208386386803760481664088964166454370748970531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37617366795277104249561 : Int) * (179095685562131246142037318549605936589375560705991 : Int) * (714778679713380257818602429108208386386803760481664088964166454370748970531 : Int) = (962444013606043574800393383122966135280628146442417438217696033630259993 : Int) * 4020310858817792733018841 * 1244543253917675879318464246466577764316925095712637 := rfl
  have hBridge23 : ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH3) = N3.frac (962444013606043574800393383122966135280628146442417438217696033630259993) (714778679713380257818602429108208386386803760481664088964166454370748970531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (714778679713380257818602429108208386386803760481664088964166454370748970531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3573893398566901289093012145541041931934018802408320444820832271853744852655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 714778679713380257818602429108208386386803760481664088964166454370748970531 + (962444013606043574800393383122966135280628146442417438217696033630259993 : Int) * 5) * (3573893398566901289093012145541041931934018802408320444820832271853744852655 : Int) = (719590899781410475692604396023823217063206901213876176155254934538900270496 : Int) * 5 * 714778679713380257818602429108208386386803760481664088964166454370748970531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH3)) = N3.frac (719590899781410475692604396023823217063206901213876176155254934538900270496) (3573893398566901289093012145541041931934018802408320444820832271853744852655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3573893398566901289093012145541041931934018802408320444820832271853744852655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3573893398566901289093012145541041931934018802408320444820832271853744852655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (719590899781410475692604396023823217063206901213876176155254934538900270496 : Int) * 3573893398566901289093012145541041931934018802408320444820832271853744852655 = (719590899781410475692604396023823217063206901213876176155254934538900270496 : Int) * 3573893398566901289093012145541041931934018802408320444820832271853744852655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH3)) = q11EdgeS004G034082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 2 3 q11EdgeS004G034082P00LogH3 q11EdgeS004G034082P00LogH2 q11EdgeS004G034082P00LogH3_exact hBridge32
theorem q11EdgeS004G034082P00LogH1_exact : hsum (q11EdgeS004G034082P00LogY ^ 2) 1 5 = q11EdgeS004G034082P00LogH1 := by
  have hBridge1 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt2 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge6 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge8 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogH1 = N3.frac (14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623) (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P00LogH2 = N3.frac (719590899781410475692604396023823217063206901213876176155254934538900270496) (3573893398566901289093012145541041931934018802408320444820832271853744852655) := rfl
  have hInt19 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3573893398566901289093012145541041931934018802408320444820832271853744852655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14368162438515738941886853914715523644479636617916387216991038053896397503525248908161411162883872855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37617366795277104249561 : Int) * (719590899781410475692604396023823217063206901213876176155254934538900270496 : Int) * (14368162438515738941886853914715523644479636617916387216991038053896397503525248908161411162883872855 : Int) = (27069114819620804882858983742862500687381387886780139620809205157037003832034792719338013989252256 : Int) * 4020310858817792733018841 * 3573893398566901289093012145541041931934018802408320444820832271853744852655 := rfl
  have hBridge23 : ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH2) = N3.frac (27069114819620804882858983742862500687381387886780139620809205157037003832034792719338013989252256) (14368162438515738941886853914715523644479636617916387216991038053896397503525248908161411162883872855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14368162438515738941886853914715523644479636617916387216991038053896397503525248908161411162883872855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14368162438515738941886853914715523644479636617916387216991038053896397503525248908161411162883872855 + (27069114819620804882858983742862500687381387886780139620809205157037003832034792719338013989252256 : Int) * 3) * (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 : Int) = (14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623 : Int) * 3 * 14368162438515738941886853914715523644479636617916387216991038053896397503525248908161411162883872855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH2)) = N3.frac (14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623) (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623 : Int) * 43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 = (14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623 : Int) * 43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH2)) = q11EdgeS004G034082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 1 4 q11EdgeS004G034082P00LogH2 q11EdgeS004G034082P00LogH1 q11EdgeS004G034082P00LogH2_exact hBridge32
theorem q11EdgeS004G034082P00LogH0_exact : hsum (q11EdgeS004G034082P00LogY ^ 2) 0 6 = q11EdgeS004G034082P00LogH0 := by
  have hBridge1 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt2 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge6 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge8 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P00LogH0 = N3.frac (57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556) (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P00LogH1 = N3.frac (14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623) (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565) := rfl
  have hInt19 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37617366795277104249561 : Int) * (14449369782974601356535430865944111146541780781576727635853465669367508515021353286319425204851629623 : Int) * (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) = (181182414362249702389346146546936662047575134254694392459174800707471009248971724607109247687589323523668615936009777448501 : Int) * 4020310858817792733018841 * 43104487315547216825660561744146570933438909853749161650973114161689192510575746724484233488651618565 := rfl
  have hBridge23 : ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH1) = N3.frac (181182414362249702389346146546936662047575134254694392459174800707471009248971724607109247687589323523668615936009777448501) (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 + (181182414362249702389346146546936662047575134254694392459174800707471009248971724607109247687589323523668615936009777448501 : Int) * 1) * (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) = (57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556 : Int) * 1 * 57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH1)) = N3.frac (57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556) (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556 : Int) * 57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 = (57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556 : Int) * 57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P00LogY ^ 2) * q11EdgeS004G034082P00LogH1)) = q11EdgeS004G034082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 0 5 q11EdgeS004G034082P00LogH1 q11EdgeS004G034082P00LogH0 q11EdgeS004G034082P00LogH1_exact hBridge32
theorem q11EdgeS004G034082P00LogP0_exact : (q11EdgeS004G034082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P00LogP0 := by
  have hBridge1 : q11EdgeS004G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P00LogP1_exact : (q11EdgeS004G034082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P00LogP1 := by
  have hBridge1 : q11EdgeS004G034082P00LogP1 = N3.frac (37617366795277104249561) (4020310858817792733018841) := rfl
  have hBridge2 : q11EdgeS004G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt4 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge8 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge10 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (37617366795277104249561 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 1 * 4020310858817792733018841 := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogP0 * (q11EdgeS004G034082P00LogY ^ 2)) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37617366795277104249561 : Int) * 4020310858817792733018841 = (37617366795277104249561 : Int) * 4020310858817792733018841 := rfl
  have hBridge19 : (q11EdgeS004G034082P00LogP0 * (q11EdgeS004G034082P00LogY ^ 2)) = q11EdgeS004G034082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 0 q11EdgeS004G034082P00LogP0 q11EdgeS004G034082P00LogP1 q11EdgeS004G034082P00LogP0_exact hBridge19
theorem q11EdgeS004G034082P00LogP2_exact : (q11EdgeS004G034082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P00LogP2 := by
  have hBridge1 : q11EdgeS004G034082P00LogP2 = N3.frac (1415066284610416436417455496219114764968692721) (16162899401528258172967068135929581354765260983281) := rfl
  have hBridge2 : q11EdgeS004G034082P00LogP1 = N3.frac (37617366795277104249561) (4020310858817792733018841) := rfl
  have hBridge3 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt4 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge8 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge10 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge9.trans hBridge8
  have hInt11 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16162899401528258172967068135929581354765260983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37617366795277104249561 : Int) * (37617366795277104249561 : Int) * (16162899401528258172967068135929581354765260983281 : Int) = (1415066284610416436417455496219114764968692721 : Int) * 4020310858817792733018841 * 4020310858817792733018841 := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogP1 * (q11EdgeS004G034082P00LogY ^ 2)) = N3.frac (1415066284610416436417455496219114764968692721) (16162899401528258172967068135929581354765260983281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16162899401528258172967068135929581354765260983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16162899401528258172967068135929581354765260983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1415066284610416436417455496219114764968692721 : Int) * 16162899401528258172967068135929581354765260983281 = (1415066284610416436417455496219114764968692721 : Int) * 16162899401528258172967068135929581354765260983281 := rfl
  have hBridge19 : (q11EdgeS004G034082P00LogP1 * (q11EdgeS004G034082P00LogY ^ 2)) = q11EdgeS004G034082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 1 q11EdgeS004G034082P00LogP1 q11EdgeS004G034082P00LogP2 q11EdgeS004G034082P00LogP1_exact hBridge19
theorem q11EdgeS004G034082P00LogP3_exact : (q11EdgeS004G034082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P00LogP3 := by
  have hBridge1 : q11EdgeS004G034082P00LogP3 = N3.frac (53231067467820019647288261031720334680628443447273983683111908145481) (64979879973943659801691129918928035126073069134696735360378768579158997321) := rfl
  have hBridge2 : q11EdgeS004G034082P00LogP2 = N3.frac (1415066284610416436417455496219114764968692721) (16162899401528258172967068135929581354765260983281) := rfl
  have hBridge3 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt4 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge8 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge10 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge9.trans hBridge8
  have hInt11 : (16162899401528258172967068135929581354765260983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64979879973943659801691129918928035126073069134696735360378768579158997321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1415066284610416436417455496219114764968692721 : Int) * (37617366795277104249561 : Int) * (64979879973943659801691129918928035126073069134696735360378768579158997321 : Int) = (53231067467820019647288261031720334680628443447273983683111908145481 : Int) * 16162899401528258172967068135929581354765260983281 * 4020310858817792733018841 := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogP2 * (q11EdgeS004G034082P00LogY ^ 2)) = N3.frac (53231067467820019647288261031720334680628443447273983683111908145481) (64979879973943659801691129918928035126073069134696735360378768579158997321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64979879973943659801691129918928035126073069134696735360378768579158997321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64979879973943659801691129918928035126073069134696735360378768579158997321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53231067467820019647288261031720334680628443447273983683111908145481 : Int) * 64979879973943659801691129918928035126073069134696735360378768579158997321 = (53231067467820019647288261031720334680628443447273983683111908145481 : Int) * 64979879973943659801691129918928035126073069134696735360378768579158997321 := rfl
  have hBridge19 : (q11EdgeS004G034082P00LogP2 * (q11EdgeS004G034082P00LogY ^ 2)) = q11EdgeS004G034082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 2 q11EdgeS004G034082P00LogP2 q11EdgeS004G034082P00LogP3 q11EdgeS004G034082P00LogP2_exact hBridge19
theorem q11EdgeS004G034082P00LogP4_exact : (q11EdgeS004G034082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P00LogP4 := by
  have hBridge1 : q11EdgeS004G034082P00LogP4 = N3.frac (2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841) (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961) := rfl
  have hBridge2 : q11EdgeS004G034082P00LogP3 = N3.frac (53231067467820019647288261031720334680628443447273983683111908145481) (64979879973943659801691129918928035126073069134696735360378768579158997321) := rfl
  have hBridge3 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt4 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge8 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge10 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge9.trans hBridge8
  have hInt11 : (64979879973943659801691129918928035126073069134696735360378768579158997321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53231067467820019647288261031720334680628443447273983683111908145481 : Int) * (37617366795277104249561 : Int) * (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 : Int) = (2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841 : Int) * 64979879973943659801691129918928035126073069134696735360378768579158997321 * 4020310858817792733018841 := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogP3 * (q11EdgeS004G034082P00LogY ^ 2)) = N3.frac (2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841) (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841 : Int) * 261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 = (2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841 : Int) * 261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 := rfl
  have hBridge19 : (q11EdgeS004G034082P00LogP3 * (q11EdgeS004G034082P00LogY ^ 2)) = q11EdgeS004G034082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 3 q11EdgeS004G034082P00LogP3 q11EdgeS004G034082P00LogP4 q11EdgeS004G034082P00LogP3_exact hBridge19
theorem q11EdgeS004G034082P00LogP5_exact : (q11EdgeS004G034082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P00LogP5 := by
  have hBridge1 : q11EdgeS004G034082P00LogP5 = N3.frac (75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801) (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201) := rfl
  have hBridge2 : q11EdgeS004G034082P00LogP4 = N3.frac (2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841) (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961) := rfl
  have hBridge3 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt4 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge8 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge10 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge9.trans hBridge8
  have hInt11 : (261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2002412589841128093120150269388903049023198881224518994493794080860574682839231275718383841 : Int) * (37617366795277104249561 : Int) * (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 : Int) = (75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801 : Int) * 261239317063922526216124616631191338990538847598479767581655237343570863700459071057480202961524961 * 4020310858817792733018841 := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogP4 * (q11EdgeS004G034082P00LogY ^ 2)) = N3.frac (75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801) (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801 : Int) * 1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 = (75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801 : Int) * 1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 := rfl
  have hBridge19 : (q11EdgeS004G034082P00LogP4 * (q11EdgeS004G034082P00LogY ^ 2)) = q11EdgeS004G034082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 4 q11EdgeS004G034082P00LogP4 q11EdgeS004G034082P00LogP5 q11EdgeS004G034082P00LogP4_exact hBridge19
theorem q11EdgeS004G034082P00LogP6_exact : (q11EdgeS004G034082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P00LogP6 := by
  have hBridge1 : q11EdgeS004G034082P00LogP6 = N3.frac (2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361) (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041) := rfl
  have hBridge2 : q11EdgeS004G034082P00LogP5 = N3.frac (75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801) (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201) := rfl
  have hBridge3 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hInt4 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge8 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge10 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge9.trans hBridge8
  have hInt11 : (1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75325488867534483293499032981578160665206102748716928083379012399654520198702688215093582838966023030432053743801 : Int) * (37617366795277104249561 : Int) * (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 : Int) = (2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361 : Int) * 1050263263142232027291156199310815984839059310331925935239996950508334614339362105888540337803980841577420714207906504790201 * 4020310858817792733018841 := rfl
  have hBridge15 : (q11EdgeS004G034082P00LogP5 * (q11EdgeS004G034082P00LogY ^ 2)) = N3.frac (2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361) (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361 : Int) * 4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 = (2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361 : Int) * 4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 := rfl
  have hBridge19 : (q11EdgeS004G034082P00LogP5 * (q11EdgeS004G034082P00LogY ^ 2)) = q11EdgeS004G034082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00LogY ^ 2) 5 q11EdgeS004G034082P00LogP5 q11EdgeS004G034082P00LogP6 q11EdgeS004G034082P00LogP5_exact hBridge19
def q11EdgeS004G034082P00LogPositive : QI := ⟨((1310866497547 : Rat) / 1099511627776), ((1310866497549 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P00LogPositive_exact : logPos q11EdgeS004G034082P00LogArgument q11EdgeS004G034082P00LogK = q11EdgeS004G034082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P00LogArgument q11EdgeS004G034082P00LogK q11EdgeS004G034082P00LogDown q11EdgeS004G034082P00LogUp q11EdgeS004G034082P00LogY q11EdgeS004G034082P00LogH0 q11EdgeS004G034082P00LogP6 q11EdgeS004G034082P00LogPositive
    q11EdgeS004G034082P00LogDown_exact q11EdgeS004G034082P00LogUp_exact q11EdgeS004G034082P00LogY_exact q11EdgeS004G034082P00LogH0_exact q11EdgeS004G034082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P00LogDown = N3.frac (905559657445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P00LogUp = N3.frac (452779828723) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G034082P00LogY = N3.frac (-193951970331) (2005071285221) := rfl
  have hBridge7 : q11EdgeS004G034082P00LogH0 = N3.frac (57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556) (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055) := rfl
  have hBridge8 : q11EdgeS004G034082P00LogP6 = N3.frac (2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361) (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (905559657445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 905559657444 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2005071285221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2005071285220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-193951970331 : Int) * 1 < (0 : Int) * 2005071285221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193951970330 rfl
  have hBridge16 : q11EdgeS004G034082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082P00LogY) = N3.frac (193951970331) (2005071285221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-193951970331) (2005071285221))
  have hInt18 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-193951970331 : Int) * (57945661887185011203402937108641815828195837202510620830659007078665874797913887548476827826906535610281807897370867540909556 : Int) * (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 : Int) = (-11238675295153464762030309064333556387216205210359045970060366316099322731867154938495048034925171598195372183859915994198221134066383036 : Int) * 2005071285221 * 57764479472822761501013590962094879166148262068255926438199832277958403788664915823869718579218946286758139281434857763461055 := rfl
  have hBridge22 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0) = N3.frac (-11238675295153464762030309064333556387216205210359045970060366316099322731867154938495048034925171598195372183859915994198221134066383036) (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11238675295153464762030309064333556387216205210359045970060366316099322731867154938495048034925171598195372183859915994198221134066383036 : Int) * (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 : Int) = (-22477350590306929524060618128667112774432410420718091940120732632198645463734309876990096069850343196390744367719831988396442268132766072 : Int) * 1 * 115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) = N3.frac (-22477350590306929524060618128667112774432410420718091940120732632198645463734309876990096069850343196390744367719831988396442268132766072) (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8466182520497106030421921062309731166691199659834975906728485968718980423142002094758652758203623437637613315462944337012267181242877078538571780533455191811061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193951970331 : Int) * (2833546543763606838427806365375163088948738565919541025003685316154819164862478885375022185927699172704158480726739691806070996660721361 : Int) * (8466182520497106030421921062309731166691199659834975906728485968718980423142002094758652758203623437637613315462944337012267181242877078538571780533455191811061 : Int) = (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491 : Int) * 2005071285221 * 4222384801428124282028359702922713629278911122486269384012958140215008203139513457181059916364324770688189044181965110655930066739705233866085177041 := rfl
  have hBridge32 : ((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) = N3.frac (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491) (8466182520497106030421921062309731166691199659834975906728485968718980423142002094758652758203623437637613315462944337012267181242877078538571780533455191811061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2005071285221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-193951970331 : Int) * (-193951970331 : Int) * (4020310858817792733018841 : Int) = (37617366795277104249561 : Int) * 2005071285221 * 2005071285221 := rfl
  have hBridge37 : (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) = N3.frac (37617366795277104249561) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082P00LogY ^ 2) = (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogY) := pow_two q11EdgeS004G034082P00LogY
  have hBridge39 : (q11EdgeS004G034082P00LogY ^ 2) = N3.frac (37617366795277104249561) (4020310858817792733018841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4020310858817792733018841 - (37617366795277104249561 : Int) * 1) * (4020310858817792733018841 : Int) = (3982693492022515628769280 : Int) * 1 * 4020310858817792733018841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2)) = N3.frac (3982693492022515628769280) (4020310858817792733018841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8466182520497106030421921062309731166691199659834975906728485968718980423142002094758652758203623437637613315462944337012267181242877078538571780533455191811061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4020310858817792733018841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8386965886656270712869188895613653598644088816106054463055393672565590042915357105271483303854361637374526046907200599464685842418048493195855116312972760186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3982693492022515628769280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491 : Int) * 4020310858817792733018841 * (8386965886656270712869188895613653598644088816106054463055393672565590042915357105271483303854361637374526046907200599464685842418048493195855116312972760186880 : Int) = (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491 : Int) * 8466182520497106030421921062309731166691199659834975906728485968718980423142002094758652758203623437637613315462944337012267181242877078538571780533455191811061 * (3982693492022515628769280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))) = N3.frac (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491) (8386965886656270712869188895613653598644088816106054463055393672565590042915357105271483303854361637374526046907200599464685842418048493195855116312972760186880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8386965886656270712869188895613653598644088816106054463055393672565590042915357105271483303854361637374526046907200599464685842418048493195855116312972760186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491 : Int) * (4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 : Int) = (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491 : Int) * 1 * 8386965886656270712869188895613653598644088816106054463055393672565590042915357105271483303854361637374526046907200599464685842418048493195855116312972760186880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2)))) = N3.frac (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491) (4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G034082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G034082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G034082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((452779828723 : Int) * 1099511627776 - (905559657445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G034082P00LogUp - q11EdgeS004G034082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (905559657445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (905559657445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (905559657445 : Int) = (1 : Int) * 1099511627776 * (905559657445 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082P00LogUp - q11EdgeS004G034082P00LogDown) / q11EdgeS004G034082P00LogDown) = N3.frac (1) (905559657445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22477350590306929524060618128667112774432410420718091940120732632198645463734309876990096069850343196390744367719831988396442268132766072 : Int) * 4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 - (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491 : Int) * 115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155) * (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 : Int) = (-8952039791398431109245781886096348219986139436103345924206295354192075712975657786944614790748815465500533567637226181744244272144142181781167432876033779332217 : Int) * 115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 * 4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) = N3.frac (-8952039791398431109245781886096348219986139436103345924206295354192075712975657786944614790748815465500533567637226181744244272144142181781167432876033779332217) (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8952039791398431109245781886096348219986139436103345924206295354192075712975657786944614790748815465500533567637226181744244272144142181781167432876033779332217 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840) * (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 : Int) = (5244768099238602027637865814099706487215344236201612940734619207997521942165956958796286414541954917393229924326650327200178002621818050248390052906080892882836076310700003031 : Int) * 46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) + ((q11EdgeS004G034082P00LogK : Rat) * L2.lo)) = N3.frac (5244768099238602027637865814099706487215344236201612940734619207997521942165956958796286414541954917393229924326650327200178002621818050248390052906080892882836076310700003031) (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9225662475321897784156107785175018958508497697716659909360933039822149047206892815798631634239797801111978651597920659411154426659853342515440627944270036205568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22477350590306929524060618128667112774432410420718091940120732632198645463734309876990096069850343196390744367719831988396442268132766072 : Int) * 4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 + (549571935187546666604298610862656577112072056317102308614652103604519841666077702471370252813515875655410190694234652023531165750019829481729940491 : Int) * 115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155) * (9225662475321897784156107785175018958508497697716659909360933039822149047206892815798631634239797801111978651597920659411154426659853342515440627944270036205568 : Int) = (-1790407958277268105334331171886210730109432198281376067793463820680510673339271670085592216258889063987727243674561431509794221959924899226933399325487144128283 : Int) * 115821899096694806943579679924555969264211592621433434049391370535192696794516038442678236701298114733543507942609115680772187162030568155 * 4193482943328135356434594447806826799322044408053027231527696836282795021457678552635741651927180818687263023453600299732342921209024246597927558156486380093440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) = N3.frac (-1790407958277268105334331171886210730109432198281376067793463820680510673339271670085592216258889063987727243674561431509794221959924899226933399325487144128283) (9225662475321897784156107785175018958508497697716659909360933039822149047206892815798631634239797801111978651597920659411154426659853342515440627944270036205568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9225662475321897784156107785175018958508497697716659909360933039822149047206892815798631634239797801111978651597920659411154426659853342515440627944270036205568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (905559657445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1790407958277268105334331171886210730109432198281376067793463820680510673339271670085592216258889063987727243674561431509794221959924899226933399325487144128283 : Int) * 905559657445 + (1 : Int) * 9225662475321897784156107785175018958508497697716659909360933039822149047206892815798631634239797801111978651597920659411154426659853342515440627944270036205568) * (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 : Int) = (-8952039791335401516748490046949445106040678750350996053677526436995323027096663435889414862567146063896854732443639785178372976371359810578206212686006057012103 : Int) * 9225662475321897784156107785175018958508497697716659909360933039822149047206892815798631634239797801111978651597920659411154426659853342515440627944270036205568 * 905559657445 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) + ((q11EdgeS004G034082P00LogUp - q11EdgeS004G034082P00LogDown) / q11EdgeS004G034082P00LogDown)) = N3.frac (-8952039791335401516748490046949445106040678750350996053677526436995323027096663435889414862567146063896854732443639785178372976371359810578206212686006057012103) (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8952039791335401516748490046949445106040678750350996053677526436995323027096663435889414862567146063896854732443639785178372976371359810578206212686006057012103 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840) * (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 : Int) = (5244768099244612998000486021304536856381434415988686081843499622404672142530318119213215794830435516773881889614429598762467343812991754185641407548627189550437509709847294249 : Int) * 46128312376609488920780538925875094792542488488583299546804665199110745236034464078993158171198989005559893257989603297055772133299266712577203139721350181027840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) + ((q11EdgeS004G034082P00LogUp - q11EdgeS004G034082P00LogDown) / q11EdgeS004G034082P00LogDown)) + ((q11EdgeS004G034082P00LogK : Rat) * L2.hi)) = N3.frac (5244768099244612998000486021304536856381434415988686081843499622404672142530318119213215794830435516773881889614429598762467343812991754185641407548627189550437509709847294249) (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1310866497547 : Int) * 4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 ≤ (5244768099238602027637865814099706487215344236201612940734619207997521942165956958796286414541954917393229924326650327200178002621818050248390052906080892882836076310700003031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153284598334087335040097531678625976785270793857760493504058901248880739635462050038235116291420018480539429580283900764046430152404241756541927806438267754713058622943789056 rfl
  have hInt115 : (5244768099238602027637865814099706487215344236201612940734619207997521942165956958796286414541954917393229924326650327200178002621818050248390052906080892882836076310700003031 : Int) * 1099511627776 < ((1310866497547 : Int)+1) * 4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4245854078939614229823158820352613989849716893118033301776842549777153161200954583471701995677477706201304638755211408784882034098090401700604062538691716245286941377056210943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) + ((q11EdgeS004G034082P00LogK : Rat) * L2.lo))) = N3.frac (1310866497547) 1099511627776 := root129_rdn_cert (1310866497547 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1310866497549 : Int)-1) * 4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 < (5244768099244612998000486021304536856381434415988686081843499622404672142530318119213215794830435516773881889614429598762467343812991754185641407548627189550437509709847294249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363277728978222778430283431414199289443565570276412791954316266166134627169327165154530291139302087498330516889088701417163985916246704586529211896364722042003956107233460223 rfl
  have hInt119 : (5244768099244612998000486021304536856381434415988686081843499622404672142530318119213215794830435516773881889614429598762467343812991754185641407548627189550437509709847294249 : Int) * 1099511627776 ≤ (1310866497549 : Int) * 4399138677273701564863256352031239966634987686975793795280901451026033900836416633509937111968897724681844068335495309548928464250494643457145990345129984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2035860948295478786432972920617040677191422116699381003326585184859899273667089468355406820829595637183513551446406608131764478334247938870616778448765261957996043892766539776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) + ((q11EdgeS004G034082P00LogUp - q11EdgeS004G034082P00LogDown) / q11EdgeS004G034082P00LogDown)) + ((q11EdgeS004G034082P00LogK : Rat) * L2.hi))) = N3.frac (1310866497549) 1099511627776 := root129_rup_cert (1310866497549 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082P00LogPositive.lo = N3.frac (1310866497547) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G034082P00LogPositive.hi = N3.frac (1310866497549) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1310866497547 : Int) * 1099511627776 = (1310866497547 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) + ((q11EdgeS004G034082P00LogK : Rat) * L2.lo))) = q11EdgeS004G034082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1310866497549 : Int) * 1099511627776 = (1310866497549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082P00LogY * q11EdgeS004G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P00LogY) * q11EdgeS004G034082P00LogP6) / ((1 : Rat) - (q11EdgeS004G034082P00LogY ^ 2))))) + ((q11EdgeS004G034082P00LogUp - q11EdgeS004G034082P00LogDown) / q11EdgeS004G034082P00LogDown)) + ((q11EdgeS004G034082P00LogK : Rat) * L2.hi))) = q11EdgeS004G034082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082P00LogValue : QI := ⟨((1310866497547 : Rat) / 1099511627776), ((1310866497549 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P00LogValue_exact : logI q11EdgeS004G034082P00LogArgument = q11EdgeS004G034082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P00LogArgument q11EdgeS004G034082P00LogK q11EdgeS004G034082P00LogPositive q11EdgeS004G034082P00LogValue q11EdgeS004G034082P00LogK_exact q11EdgeS004G034082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P00LogArgument = N3.frac (233167585055103733470288549548670674623521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (233167585055103733470288549548670674623521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233167585055103733470288549548670674623520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P00LogPositive.lo = N3.frac (1310866497547) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082P00LogPositive.hi = N3.frac (1310866497549) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G034082P00LogValue.lo = N3.frac (1310866497547) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082P00LogValue.hi = N3.frac (1310866497549) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1310866497547 : Int) * 1099511627776 = (1310866497547 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082P00LogPositive.lo = q11EdgeS004G034082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1310866497549 : Int) * 1099511627776 = (1310866497549 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G034082P00LogPositive.hi = q11EdgeS004G034082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P00AtanMagnitude : Rat := ((134950383917976383013 : Rat) / 87726297830000000000)
def q11EdgeS004G034082P00AtanReduced : Rat := ((87726297830000000000 : Rat) / 134950383917976383013)
def q11EdgeS004G034082P00AtanRatio : Rat := ((-53945960433929149039 : Rat) / 802980429161905532052)
def q11EdgeS004G034082P00AtanDown : Rat := ((-73867567147 : Rat) / 1099511627776)
def q11EdgeS004G034082P00AtanUp : Rat := ((-36933783573 : Rat) / 549755813888)
def q11EdgeS004G034082P00AtanIndex : Nat := 3
theorem q11EdgeS004G034082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P00AtanArgument = q11EdgeS004G034082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P00AtanArgument = N3.frac (134950383917976383013) (87726297830000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt5 : (0 : Int) * 87726297830000000000 ≤ (134950383917976383013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134950383917976383013 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P00AtanMagnitude = N3.frac (134950383917976383013) (87726297830000000000) := rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (134950383917976383013 : Int) * 87726297830000000000 = (134950383917976383013 : Int) * 87726297830000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P00AtanArgument = q11EdgeS004G034082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P00AtanMagnitude = q11EdgeS004G034082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P00AtanMagnitude = N3.frac (134950383917976383013) (87726297830000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt5 : (1 : Int) * 87726297830000000000 < (134950383917976383013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47224086087976383012 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134950383917976383013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (134950383917976383013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87726297830000000000 * (134950383917976383013 : Int) = (87726297830000000000 : Int) * 1 * (134950383917976383013 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082P00AtanMagnitude) = N3.frac (87726297830000000000) (134950383917976383013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082P00AtanReduced = N3.frac (87726297830000000000) (134950383917976383013) := rfl
  have hInt14 : (134950383917976383013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (134950383917976383013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87726297830000000000 : Int) * 134950383917976383013 = (87726297830000000000 : Int) * 134950383917976383013 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082P00AtanMagnitude) = q11EdgeS004G034082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082P00AtanIndex_exact : atIdx q11EdgeS004G034082P00AtanReduced = q11EdgeS004G034082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P00AtanReduced = N3.frac (87726297830000000000) (134950383917976383013) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (134950383917976383013 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134950383917976383012 rfl
  have hInt12 : (1 : Int) * 134950383917976383013 ≤ (87726297830000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566859998722023616987 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (134950383917976383013 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134950383917976383012 rfl
  have hInt24 : (3 : Int) * 134950383917976383013 ≤ (87726297830000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296959230886070850961 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (134950383917976383013 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134950383917976383012 rfl
  have hInt36 : (5 : Int) * 134950383917976383013 ≤ (87726297830000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27058463050118084935 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P00AtanIndex]
theorem q11EdgeS004G034082P00AtanRatio_exact : (q11EdgeS004G034082P00AtanReduced - (q11EdgeS004G034082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P00AtanReduced * ((q11EdgeS004G034082P00AtanIndex : Rat) / 4)) = q11EdgeS004G034082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P00AtanReduced = N3.frac (87726297830000000000) (134950383917976383013) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (134950383917976383013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539801535671905532052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87726297830000000000 : Int) * 4 - (3 : Int) * 134950383917976383013) * (539801535671905532052 : Int) = (-53945960433929149039 : Int) * 134950383917976383013 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P00AtanReduced - ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-53945960433929149039) (539801535671905532052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (134950383917976383013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44983461305992127671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87726297830000000000 : Int) * (3 : Int) * (44983461305992127671 : Int) = (21931574457500000000 : Int) * 134950383917976383013 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P00AtanReduced * ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21931574457500000000) (44983461305992127671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44983461305992127671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44983461305992127671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 44983461305992127671 + (21931574457500000000 : Int) * 1) * (44983461305992127671 : Int) = (66915035763492127671 : Int) * 1 * 44983461305992127671 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P00AtanReduced * ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (66915035763492127671) (44983461305992127671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (539801535671905532052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (44983461305992127671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (802980429161905532052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66915035763492127671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-53945960433929149039 : Int) * 44983461305992127671 * (802980429161905532052 : Int) = (-53945960433929149039 : Int) * 539801535671905532052 * (66915035763492127671 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P00AtanReduced - ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P00AtanReduced * ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-53945960433929149039) (802980429161905532052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P00AtanRatio = N3.frac (-53945960433929149039) (802980429161905532052) := rfl
  have hInt35 : (802980429161905532052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (802980429161905532052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-53945960433929149039 : Int) * 802980429161905532052 = (-53945960433929149039 : Int) * 802980429161905532052 := rfl
  have hBridge38 : ((q11EdgeS004G034082P00AtanReduced - ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P00AtanReduced * ((q11EdgeS004G034082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P00AtanDown_exact : rdn q11EdgeS004G034082P00AtanRatio = q11EdgeS004G034082P00AtanDown := by
  have hBridge1 : q11EdgeS004G034082P00AtanRatio = N3.frac (-53945960433929149039) (802980429161905532052) := rfl
  have hInt2 : 0 < (802980429161905532052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73867567147 : Int) * 802980429161905532052 ≤ (-53945960433929149039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194803863996474588380 rfl
  have hInt4 : (-53945960433929149039 : Int) * 1099511627776 < ((-73867567147 : Int)+1) * 802980429161905532052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608176565165430943671 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P00AtanRatio) = N3.frac (-73867567147) 1099511627776 := root129_rdn_cert (-73867567147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73867567147 : Int) * 1099511627776 = (-73867567147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P00AtanRatio) = q11EdgeS004G034082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P00AtanUp_exact : rup q11EdgeS004G034082P00AtanRatio = q11EdgeS004G034082P00AtanUp := by
  have hBridge1 : q11EdgeS004G034082P00AtanRatio = N3.frac (-53945960433929149039) (802980429161905532052) := rfl
  have hInt2 : 0 < (802980429161905532052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73867567146 : Int)-1) * 802980429161905532052 < (-53945960433929149039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194803863996474588379 rfl
  have hInt4 : (-53945960433929149039 : Int) * 1099511627776 ≤ (-73867567146 : Int) * 802980429161905532052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608176565165430943672 rfl
  have hBridge5 : (rup q11EdgeS004G034082P00AtanRatio) = N3.frac (-73867567146) 1099511627776 := root129_rup_cert (-73867567146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P00AtanUp = N3.frac (-36933783573) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73867567146 : Int) * 549755813888 = (-36933783573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P00AtanRatio) = q11EdgeS004G034082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P00AtanH0 : Rat := ((812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G034082P00AtanH1 : Rat := ((223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G034082P00AtanH2 : Rat := ((110953764836319364079410260141285228091548925087690917955124028508564091783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G034082P00AtanH3 : Rat := ((13107510423370555294090889498475114864451017024269 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G034082P00AtanH4 : Rat := ((1204461478043179267117405 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G034082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P00AtanP1 : Rat := ((5456417476216553719609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G034082P00AtanP2 : Rat := ((29772491674761425576381598487244493391112881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G034082P00AtanP3 : Rat := ((162451143884680094459839499406852878715628789561956668404542183529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G034082P00AtanP4 : Rat := ((886401260523738395542963352924963398850559901805085511178209038289919970197951684120161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G034082P00AtanP5 : Rat := ((4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G034082P00AtanP6 : Rat := ((26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G034082P00AtanH6_exact : hsum (-q11EdgeS004G034082P00AtanDown ^ 2) 6 0 = q11EdgeS004G034082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge8 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (-5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P00AtanH5_exact : hsum (-q11EdgeS004G034082P00AtanDown ^ 2) 5 1 = q11EdgeS004G034082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge8 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (-5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5456417476216553719609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH6)) = q11EdgeS004G034082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P00AtanDown ^ 2) 5 0 q11EdgeS004G034082P00AtanH6 q11EdgeS004G034082P00AtanH5 q11EdgeS004G034082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_430e491cac8ea7ed : q11EdgeS004G034082P00AtanH4 = N3.frac (1204461478043179267117405) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanH4_exact : hsum (-q11EdgeS004G034082P00AtanDown ^ 2) 4 2 = q11EdgeS004G034082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge8 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (-5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P00AtanH4 = N3.frac (1204461478043179267117405) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_430e491cac8ea7ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5456417476216553719609 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-496037952383323065419 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH5) = N3.frac (-496037952383323065419) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-496037952383323065419 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204461478043179267117405 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH5)) = N3.frac (1204461478043179267117405) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204461478043179267117405 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204461478043179267117405 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH5)) = q11EdgeS004G034082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P00AtanDown ^ 2) 4 1 q11EdgeS004G034082P00AtanH5 q11EdgeS004G034082P00AtanH4 q11EdgeS004G034082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_212d6a20fcbe2652 : q11EdgeS004G034082P00AtanH3 = N3.frac (13107510423370555294090889498475114864451017024269) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanH3_exact : hsum (-q11EdgeS004G034082P00AtanDown ^ 2) 3 3 = q11EdgeS004G034082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge8 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (-5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P00AtanH3 = N3.frac (13107510423370555294090889498475114864451017024269) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_212d6a20fcbe2652
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P00AtanH4 = N3.frac (1204461478043179267117405) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_430e491cac8ea7ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5456417476216553719609 : Int) * (1204461478043179267117405 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-6572044658224424248896285138776044636053694645 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH4) = N3.frac (-6572044658224424248896285138776044636053694645) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-6572044658224424248896285138776044636053694645 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13107510423370555294090889498475114864451017024269 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH4)) = N3.frac (13107510423370555294090889498475114864451017024269) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13107510423370555294090889498475114864451017024269 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13107510423370555294090889498475114864451017024269 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH4)) = q11EdgeS004G034082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P00AtanDown ^ 2) 3 2 q11EdgeS004G034082P00AtanH4 q11EdgeS004G034082P00AtanH3 q11EdgeS004G034082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e2ba39211cdc7eb : q11EdgeS004G034082P00AtanH2 = N3.frac (110953764836319364079410260141285228091548925087690917955124028508564091783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanH2_exact : hsum (-q11EdgeS004G034082P00AtanDown ^ 2) 2 4 = q11EdgeS004G034082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge8 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (-5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P00AtanH2 = N3.frac (110953764836319364079410260141285228091548925087690917955124028508564091783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e2ba39211cdc7eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P00AtanH3 = N3.frac (13107510423370555294090889498475114864451017024269) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_212d6a20fcbe2652
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5456417476216553719609 : Int) * (13107510423370555294090889498475114864451017024269 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-71520048943769736867496481103727681116512083094615281307432434574190821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH3) = N3.frac (-71520048943769736867496481103727681116512083094615281307432434574190821) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-71520048943769736867496481103727681116512083094615281307432434574190821 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110953764836319364079410260141285228091548925087690917955124028508564091783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH3)) = N3.frac (110953764836319364079410260141285228091548925087690917955124028508564091783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110953764836319364079410260141285228091548925087690917955124028508564091783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110953764836319364079410260141285228091548925087690917955124028508564091783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH3)) = q11EdgeS004G034082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P00AtanDown ^ 2) 2 3 q11EdgeS004G034082P00AtanH3 q11EdgeS004G034082P00AtanH2 q11EdgeS004G034082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ce408e6074d97e2 : q11EdgeS004G034082P00AtanH1 = N3.frac (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanH1_exact : hsum (-q11EdgeS004G034082P00AtanDown ^ 2) 1 5 = q11EdgeS004G034082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge8 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (-5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P00AtanH1 = N3.frac (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ce408e6074d97e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P00AtanH2 = N3.frac (110953764836319364079410260141285228091548925087690917955124028508564091783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e2ba39211cdc7eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5456417476216553719609 : Int) * (110953764836319364079410260141285228091548925087690917955124028508564091783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-605410061504914708160028022557044743544087312766522453322766097685761078585291310495181522872847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH2) = N3.frac (-605410061504914708160028022557044743544087312766522453322766097685761078585291310495181522872847) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-605410061504914708160028022557044743544087312766522453322766097685761078585291310495181522872847 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH2)) = N3.frac (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH2)) = q11EdgeS004G034082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P00AtanDown ^ 2) 1 4 q11EdgeS004G034082P00AtanH2 q11EdgeS004G034082P00AtanH1 q11EdgeS004G034082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_812d9da3b4ad7c6e : q11EdgeS004G034082P00AtanH0 = N3.frac (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanH0_exact : hsum (-q11EdgeS004G034082P00AtanDown ^ 2) 0 6 = q11EdgeS004G034082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge8 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (-5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P00AtanH0 = N3.frac (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_812d9da3b4ad7c6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P00AtanH1 = N3.frac (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ce408e6074d97e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5456417476216553719609 : Int) * (223673228710190643943317251125245927289739887534682018391116602723647310128381966441915837605467633 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1220454514096066438558156155881508820551071184117985054159970758328702427527536530608263809385366275535145123762006915497 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH1) = N3.frac (-1220454514096066438558156155881508820551071184117985054159970758328702427527536530608263809385366275535145123762006915497) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1220454514096066438558156155881508820551071184117985054159970758328702427527536530608263809385366275535145123762006915497 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH1)) = N3.frac (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P00AtanDown ^ 2)) * q11EdgeS004G034082P00AtanH1)) = q11EdgeS004G034082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P00AtanDown ^ 2) 0 5 q11EdgeS004G034082P00AtanH1 q11EdgeS004G034082P00AtanH0 q11EdgeS004G034082P00AtanH1_exact hBridge33
theorem q11EdgeS004G034082P00AtanP0_exact : (q11EdgeS004G034082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0bbd4ab5cea45f8 : q11EdgeS004G034082P00AtanP1 = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanP1_exact : (q11EdgeS004G034082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P00AtanP1 = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0bbd4ab5cea45f8
  have hBridge2 : q11EdgeS004G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge10 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5456417476216553719609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00AtanP0 * (q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5456417476216553719609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5456417476216553719609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P00AtanP0 * (q11EdgeS004G034082P00AtanDown ^ 2)) = q11EdgeS004G034082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00AtanDown ^ 2) 0 q11EdgeS004G034082P00AtanP0 q11EdgeS004G034082P00AtanP1 q11EdgeS004G034082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b179447dea813ee : q11EdgeS004G034082P00AtanP2 = N3.frac (29772491674761425576381598487244493391112881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanP2_exact : (q11EdgeS004G034082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P00AtanP2 = N3.frac (29772491674761425576381598487244493391112881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b179447dea813ee
  have hBridge2 : q11EdgeS004G034082P00AtanP1 = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0bbd4ab5cea45f8
  have hBridge3 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge10 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5456417476216553719609 : Int) * (5456417476216553719609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29772491674761425576381598487244493391112881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00AtanP1 * (q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (29772491674761425576381598487244493391112881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29772491674761425576381598487244493391112881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29772491674761425576381598487244493391112881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P00AtanP1 * (q11EdgeS004G034082P00AtanDown ^ 2)) = q11EdgeS004G034082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00AtanDown ^ 2) 1 q11EdgeS004G034082P00AtanP1 q11EdgeS004G034082P00AtanP2 q11EdgeS004G034082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c7abd3965da8c6c5 : q11EdgeS004G034082P00AtanP3 = N3.frac (162451143884680094459839499406852878715628789561956668404542183529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanP3_exact : (q11EdgeS004G034082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P00AtanP3 = N3.frac (162451143884680094459839499406852878715628789561956668404542183529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7abd3965da8c6c5
  have hBridge2 : q11EdgeS004G034082P00AtanP2 = N3.frac (29772491674761425576381598487244493391112881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b179447dea813ee
  have hBridge3 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge10 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29772491674761425576381598487244493391112881 : Int) * (5456417476216553719609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (162451143884680094459839499406852878715628789561956668404542183529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00AtanP2 * (q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (162451143884680094459839499406852878715628789561956668404542183529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162451143884680094459839499406852878715628789561956668404542183529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (162451143884680094459839499406852878715628789561956668404542183529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P00AtanP2 * (q11EdgeS004G034082P00AtanDown ^ 2)) = q11EdgeS004G034082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00AtanDown ^ 2) 2 q11EdgeS004G034082P00AtanP2 q11EdgeS004G034082P00AtanP3 q11EdgeS004G034082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd5e6384de87e68e : q11EdgeS004G034082P00AtanP4 = N3.frac (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanP4_exact : (q11EdgeS004G034082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P00AtanP4 = N3.frac (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd5e6384de87e68e
  have hBridge2 : q11EdgeS004G034082P00AtanP3 = N3.frac (162451143884680094459839499406852878715628789561956668404542183529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7abd3965da8c6c5
  have hBridge3 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge10 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162451143884680094459839499406852878715628789561956668404542183529 : Int) * (5456417476216553719609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00AtanP3 * (q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P00AtanP3 * (q11EdgeS004G034082P00AtanDown ^ 2)) = q11EdgeS004G034082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00AtanDown ^ 2) 3 q11EdgeS004G034082P00AtanP3 q11EdgeS004G034082P00AtanP4 q11EdgeS004G034082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fca7ca2dabe4089b : q11EdgeS004G034082P00AtanP5 = N3.frac (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanP5_exact : (q11EdgeS004G034082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P00AtanP5 = N3.frac (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fca7ca2dabe4089b
  have hBridge2 : q11EdgeS004G034082P00AtanP4 = N3.frac (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd5e6384de87e68e
  have hBridge3 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge10 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (886401260523738395542963352924963398850559901805085511178209038289919970197951684120161 : Int) * (5456417476216553719609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00AtanP4 * (q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P00AtanP4 * (q11EdgeS004G034082P00AtanDown ^ 2)) = q11EdgeS004G034082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00AtanDown ^ 2) 4 q11EdgeS004G034082P00AtanP4 q11EdgeS004G034082P00AtanP5 q11EdgeS004G034082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_89ea07ffaf96bf1d : q11EdgeS004G034082P00AtanP6 = N3.frac (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanP6_exact : (q11EdgeS004G034082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P00AtanP6 = N3.frac (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89ea07ffaf96bf1d
  have hBridge2 : q11EdgeS004G034082P00AtanP5 = N3.frac (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fca7ca2dabe4089b
  have hBridge3 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73867567147 : Int) * (-73867567147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5456417476216553719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P00AtanDown ^ 2) = (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanDown) := pow_two q11EdgeS004G034082P00AtanDown
  have hBridge10 : (q11EdgeS004G034082P00AtanDown ^ 2) = N3.frac (5456417476216553719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4836575328862108584325347552724204427390828394485384310735330207664226795338127622714175029562722683057937049 : Int) * (5456417476216553719609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P00AtanP5 * (q11EdgeS004G034082P00AtanDown ^ 2)) = N3.frac (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P00AtanP5 * (q11EdgeS004G034082P00AtanDown ^ 2)) = q11EdgeS004G034082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P00AtanDown ^ 2) 5 q11EdgeS004G034082P00AtanP5 q11EdgeS004G034082P00AtanP6 q11EdgeS004G034082P00AtanP5_exact hBridge19
def q11EdgeS004G034082P00AtanSeries : QI := ⟨((-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353 : Rat) / (4095 * 2 ^ 520)), ((-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G034082P00AtanShifted : QI := ⟨((772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919 : Rat) / (390529632568359375 * 2 ^ 520)), ((772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G034082P00AtanPositive : QI := ⟨((1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919 : Rat) / (390529632568359375 * 2 ^ 520)), ((1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G034082P00AtanValue : QI := ⟨((1093328609361 : Rat) / 1099511627776), ((1093328609363 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c874bdcf3b6de541 : q11EdgeS004G034082P00AtanSeries.lo = N3.frac (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61e17b103a7ad137 : q11EdgeS004G034082P00AtanSeries.hi = N3.frac (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanSeries_exact : atser q11EdgeS004G034082P00AtanRatio = q11EdgeS004G034082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P00AtanRatio q11EdgeS004G034082P00AtanDown q11EdgeS004G034082P00AtanUp q11EdgeS004G034082P00AtanH0 q11EdgeS004G034082P00AtanP6 q11EdgeS004G034082P00AtanSeries
    q11EdgeS004G034082P00AtanDown_exact q11EdgeS004G034082P00AtanUp_exact q11EdgeS004G034082P00AtanH0_exact q11EdgeS004G034082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P00AtanDown = N3.frac (-73867567147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P00AtanUp = N3.frac (-36933783573) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G034082P00AtanH0 = N3.frac (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_812d9da3b4ad7c6e
  have hBridge7 : q11EdgeS004G034082P00AtanP6 = N3.frac (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89ea07ffaf96bf1d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-73867567147 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73867567146 rfl
  have hBridge11 : q11EdgeS004G034082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-73867567147 : Int) * (812188257083280139303056383025067231593306253557087421487497726551975298507777439777730022473858050626774354047653453497943 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-59994370616104094060980031155431104713907949480363162704476828937087880148008618934513221190325528606819780033632592714045746578878621 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanH0) = N3.frac (-59994370616104094060980031155431104713907949480363162704476828937087880148008618934513221190325528606819780033632592714045746578878621) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082P00AtanDown) = N3.frac (73867567147) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73867567147) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73867567147 : Int) * (26390374149441034851356658083852683692176000843463862831270093711605382652510981601953396701785159884880611968457020998411118893841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1949392734518288654399755105054508469087962620846495523756841178534993056250983901637174157233843632564549394658450844583722305202200432241627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082P00AtanDown) * q11EdgeS004G034082P00AtanP6) = N3.frac (1949392734518288654399755105054508469087962620846495523756841178534993056250983901637174157233843632564549394658450844583722305202200432241627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1949392734518288654399755105054508469087962620846495523756841178534993056250983901637174157233843632564549394658450844583722305202200432241627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1949392734518288654399755105054508469087962620846495523756841178534993056250983901637174157233843632564549394658450844583722305202200432241627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082P00AtanDown) * q11EdgeS004G034082P00AtanP6) / (13 : Rat)) = N3.frac (1949392734518288654399755105054508469087962620846495523756841178534993056250983901637174157233843632564549394658450844583722305202200432241627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-59994370616104094060980031155431104713907949480363162704476828937087880148008618934513221190325528606819780033632592714045746578878621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1949392734518288654399755105054508469087962620846495523756841178534993056250983901637174157233843632564549394658450844583722305202200432241627 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanH0) - (((-q11EdgeS004G034082P00AtanDown) * q11EdgeS004G034082P00AtanP6) / (13 : Rat))) = N3.frac (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-59994370616104094060980031155431104713907949480363162704476828937087880148008618934513221190325528606819780033632592714045746578878621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1949392734518288654399755105054508469087962620846495523756841178534993056250983901637174157233843632564549394658450844583722305202200432241627 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-942873667701386456950594484366912733206634738350542875207767204003931032723393114314596802436032587729880885690814752720893263046826168785181651805342003710343 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanH0) + (((-q11EdgeS004G034082P00AtanDown) * q11EdgeS004G034082P00AtanP6) / (13 : Rat))) = N3.frac (-942873667701386456950594484366912733206634738350542875207767204003931032723393114314596802436032587729880885690814752720893263046826168785181651805342003710343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36933783573 : Int) * 1099511627776 - (-73867567147 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G034082P00AtanUp - q11EdgeS004G034082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-942873667701386456950594484366912733206634738350542875207767204003931032723393114314596802436032587729880885690814752720893263046826168785181651805342003710343 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanH0) + (((-q11EdgeS004G034082P00AtanDown) * q11EdgeS004G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P00AtanUp - q11EdgeS004G034082P00AtanDown)) = N3.frac (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082P00AtanSeries.lo = N3.frac (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c874bdcf3b6de541
  have hBridge53 : q11EdgeS004G034082P00AtanSeries.hi = N3.frac (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61e17b103a7ad137
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanH0) - (((-q11EdgeS004G034082P00AtanDown) * q11EdgeS004G034082P00AtanP6) / (13 : Rat))) = q11EdgeS004G034082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082P00AtanDown * q11EdgeS004G034082P00AtanH0) + (((-q11EdgeS004G034082P00AtanDown) * q11EdgeS004G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P00AtanUp - q11EdgeS004G034082P00AtanDown)) = q11EdgeS004G034082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d70ff6d67b6fae06 : q11EdgeS004G034082P00AtanShifted.lo = N3.frac (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00f4dbbebf96e1a5 : q11EdgeS004G034082P00AtanShifted.hi = N3.frac (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanShifted_exact : atanS q11EdgeS004G034082P00AtanReduced = q11EdgeS004G034082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P00AtanReduced q11EdgeS004G034082P00AtanRatio q11EdgeS004G034082P00AtanIndex q11EdgeS004G034082P00AtanSeries q11EdgeS004G034082P00AtanShifted
    q11EdgeS004G034082P00AtanIndex_exact q11EdgeS004G034082P00AtanRatio_exact q11EdgeS004G034082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P00AtanSeries.lo = N3.frac (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c874bdcf3b6de541
  have hBridge9 : q11EdgeS004G034082P00AtanSeries.hi = N3.frac (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61e17b103a7ad137
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-942873667701387685068017230888765005052350922690878400624218337296110999533335591360222240555890619149599943012303268387011897870858256530233929191614315935353 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P00AtanSeries.lo) = N3.frac (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-942873667688602896637050496179405092550631722328502365813554147141162784973727217044129862221639934237835886068915261437951102926069309324774966277012745439623 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P00AtanSeries.hi) = N3.frac (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P00AtanShifted.lo = N3.frac (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d70ff6d67b6fae06
  have hBridge21 : q11EdgeS004G034082P00AtanShifted.hi = N3.frac (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00f4dbbebf96e1a5
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P00AtanSeries.lo) = q11EdgeS004G034082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P00AtanSeries.hi) = q11EdgeS004G034082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_203dd095b0d149f7 : q11EdgeS004G034082P00AtanPositive.lo = N3.frac (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35516f8fd582339e : q11EdgeS004G034082P00AtanPositive.hi = N3.frac (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P00AtanPositive_exact : atanP q11EdgeS004G034082P00AtanMagnitude = q11EdgeS004G034082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P00AtanMagnitude q11EdgeS004G034082P00AtanReduced q11EdgeS004G034082P00AtanShifted q11EdgeS004G034082P00AtanPositive
    q11EdgeS004G034082P00AtanReduced_exact q11EdgeS004G034082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P00AtanMagnitude = N3.frac (134950383917976383013) (87726297830000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt7 : (1 : Int) * 87726297830000000000 < (134950383917976383013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47224086087976383012 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082P00AtanShifted.lo = N3.frac (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d70ff6d67b6fae06
  have hBridge24 : q11EdgeS004G034082P00AtanShifted.hi = N3.frac (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00f4dbbebf96e1a5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (772663843842937551560250230867208456825917398180700371899189557199214729928975703177500868392165124857319442485180437758884333311122752269988122411285815736332905584595833641 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P00AtanShifted.hi) = N3.frac (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (772663843841718299122179703988996735797289559831501535818350079762005444919081948385404274725873183626689998571945504368231027385528135927225178172143303383967769884090952919 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P00AtanShifted.lo) = N3.frac (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082P00AtanPositive.lo = N3.frac (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_203dd095b0d149f7
  have hBridge46 : q11EdgeS004G034082P00AtanPositive.hi = N3.frac (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35516f8fd582339e
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P00AtanShifted.hi) = q11EdgeS004G034082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P00AtanShifted.lo) = q11EdgeS004G034082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082P00AtanValue_exact : atanI q11EdgeS004G034082P00AtanArgument = q11EdgeS004G034082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P00AtanArgument q11EdgeS004G034082P00AtanMagnitude q11EdgeS004G034082P00AtanPositive q11EdgeS004G034082P00AtanValue
    q11EdgeS004G034082P00AtanMagnitude_exact q11EdgeS004G034082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P00AtanArgument = N3.frac (134950383917976383013) (87726297830000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt7 : (0 : Int) * 87726297830000000000 ≤ (134950383917976383013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134950383917976383013 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P00AtanPositive.lo = N3.frac (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_203dd095b0d149f7
  have hBridge10 : q11EdgeS004G034082P00AtanPositive.hi = N3.frac (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35516f8fd582339e
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1093328609361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 738919088780167271369357694415636285899261203984531985557394418738596423053267578394662592512082387477633730947912700140288854699050372236604490248541945467547149929906438144 rfl
  have hInt13 : (1332915517835289442073656008029645948349485584904020224272427017952841374996906265241463308671460998005105723514624389005681959003398347312475856859497361003983905300144712919 : Int) * 1099511627776 < ((1093328609361 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 601534365153302824401043486435265566933453713870103045736013396496770366574446651830036510295375364875654366202323148937985611856489696218733541799307526532452850070093561855 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P00AtanPositive.lo) = N3.frac (1093328609361) 1099511627776 := root129_rdn_cert (1093328609361 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1093328609363 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 739047875068699611613241284757400147691993535686874995589731840531665857638469467159364665807521785077155780073398605005964570088822221254071692082465658907055716003559243775 rfl
  have hInt17 : (1332915517836508694518428802177525019856965429157473569617430069979323835163267059109736736285891510386858662941896611158101705414744142900630173431417573698625731160888841001 : Int) * 1099511627776 ≤ (1093328609363 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 601405578864770484157159896093501705140721382167760035703675974703700931989244763065334436999935967276132317076837244072309896466717847201266339965383813092944283996440756224 rfl
  have hBridge18 : (rup q11EdgeS004G034082P00AtanPositive.hi) = N3.frac (1093328609363) 1099511627776 := root129_rup_cert (1093328609363 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P00AtanValue.lo = N3.frac (1093328609361) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082P00AtanValue.hi = N3.frac (1093328609363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1093328609361 : Int) * 1099511627776 = (1093328609361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P00AtanPositive.lo) = q11EdgeS004G034082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1093328609363 : Int) * 1099511627776 = (1093328609363 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P00AtanPositive.hi) = q11EdgeS004G034082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P00 : EV := ⟨⟨((405787607883 : Rat) / 1099511627776), ((405787607887 : Rat) / 1099511627776)⟩, ⟨((1310866497547 : Rat) / 2199023255552), ((1310866497549 : Rat) / 2199023255552)⟩, ⟨((1093328609361 : Rat) / 1099511627776), ((1093328609363 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082P00AtU_exact : edge q11EdgeS004G034082P00U q11EdgeS004G034082Y = q11EdgeS004G034082P00 := by
  refine q11Edge082_exact q11EdgeS004G034082P00U q11EdgeS004G034082Y q11EdgeS004G034082P00LogArgument q11EdgeS004G034082P00AtanArgument q11EdgeS004G034082P00LogValue q11EdgeS004G034082P00AtanValue q11EdgeS004G034082P00
    q11EdgeS004G034082P00LogArgument_exact q11EdgeS004G034082P00AtanArgument_exact q11EdgeS004G034082P00LogValue_exact q11EdgeS004G034082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P00U = N3.frac (404851151753929149039) (266039101064644805000) := rfl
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
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (404851151753929149039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404851151753929149039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P00LogValue.lo = N3.frac (1310866497547) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082P00LogValue.hi = N3.frac (1310866497549) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1310866497547 : Int) * (2199023255552 : Int) = (1310866497547 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.lo) = N3.frac (1310866497547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1310866497549 : Int) * (2199023255552 : Int) = (1310866497549 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.hi) = N3.frac (1310866497549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P00AtanValue.lo = N3.frac (1093328609361) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082P00AtanValue.hi = N3.frac (1093328609363) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1310866497547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-888156758005 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.lo) - (1 : Rat)) = N3.frac (-888156758005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117005234025460553659524841472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (404851151753929149039 : Int) * (-888156758005 : Int) * (117005234025460553659524841472000 : Int) = (-71914257283271996506189340261439 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.lo) - (1 : Rat))) = N3.frac (-71914257283271996506189340261439) (117005234025460553659524841472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (1093328609361 : Int) * (457051695411955287732518912 : Int) = (449595333800919431187328125 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.lo) = N3.frac (449595333800919431187328125) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117005234025460553659524841472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117005234025460553659524841472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-71914257283271996506189340261439 : Int) * 457051695411955287732518912 + (449595333800919431187328125 : Int) * 117005234025460553659524841472000) * (117005234025460553659524841472000 : Int) = (43182148169763377877766659738561 : Int) * 117005234025460553659524841472000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.lo)) = N3.frac (43182148169763377877766659738561) (117005234025460553659524841472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1310866497549 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-888156758003 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.hi) - (1 : Rat)) = N3.frac (-888156758003) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (404851151753929149039 : Int) * (-888156758003 : Int) * (585026170127302768297624207360000 : Int) = (-359571286415550280227438843009117 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.hi) - (1 : Rat))) = N3.frac (-359571286415550280227438843009117) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (1093328609363 : Int) * (457051695411955287732518912 : Int) = (449595333801741865229484375 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.hi) = N3.frac (449595333801741865229484375) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-359571286415550280227438843009117 : Int) * 457051695411955287732518912 + (449595333801741865229484375 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (215910740850679307266301156990883 : Int) * 585026170127302768297624207360000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.hi)) = N3.frac (215910740850679307266301156990883) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117005234025460553659524841472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (405787607883 : Int) * 117005234025460553659524841472000 ≤ (43182148169763377877766659738561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18714008260061349309855182094336 rfl
  have hInt80 : (43182148169763377877766659738561 : Int) * 1099511627776 < ((405787607883 : Int)+1) * 117005234025460553659524841472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98291225765399204349669659377663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.lo))) = N3.frac (405787607883) 1099511627776 := root129_rdn_cert (405787607883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((405787607887 : Int)-1) * 585026170127302768297624207360000 < (215910740850679307266301156990883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386241642972206232096654080606207 rfl
  have hInt84 : (215910740850679307266301156990883 : Int) * 1099511627776 ≤ (405787607887 : Int) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198784527155096536200970126753792 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.hi))) = N3.frac (405787607887) 1099511627776 := root129_rup_cert (405787607887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P00.g.lo = N3.frac (405787607883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (405787607883 : Int) * 1099511627776 = (405787607883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.lo))) = q11EdgeS004G034082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P00.g.hi = N3.frac (405787607887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (405787607887 : Int) * 1099511627776 = (405787607887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P00AtanValue.hi))) = q11EdgeS004G034082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P00.l.lo = N3.frac (1310866497547) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1310866497547 : Int) * 2199023255552 = (1310866497547 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.lo) = q11EdgeS004G034082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P00.l.hi = N3.frac (1310866497549) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1310866497549 : Int) * 2199023255552 = (1310866497549 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P00LogValue.hi) = q11EdgeS004G034082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P00.a.lo = N3.frac (1093328609361) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1093328609361 : Int) * 1099511627776 = (1093328609361 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082P00AtanValue.lo = q11EdgeS004G034082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P00.a.hi = N3.frac (1093328609363) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1093328609363 : Int) * 1099511627776 = (1093328609363 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082P00AtanValue.hi = q11EdgeS004G034082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P00_exact : edge (q11EdgeS004G034082X - pinnedEdge 0) q11EdgeS004G034082Y = q11EdgeS004G034082P00 := by
  rw [q11EdgeS004G034082P00U_exact]
  exact q11EdgeS004G034082P00AtU_exact

end Li2Lean.P0.Q11Data
end
