/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082P02U : Rat := ((2382735901094454049981 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082P02LogArgument : Rat := ((5680092941787065085983700703319813246100361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082P02AtanArgument : Rat := ((2382735901094454049981 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082P02U_exact : q11EdgeS000G023082X - pinnedEdge 2 = q11EdgeS000G023082P02U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (16 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (2382735901094454049981 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 2) = N3.frac (2382735901094454049981) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P02U = N3.frac (2382735901094454049981) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382735901094454049981 : Int) * 1250406181029753845000 = (2382735901094454049981 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 2) = q11EdgeS000G023082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P02LogArgument_exact : q11EdgeS000G023082P02U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P02LogArgument := by
  have hBridge1 : q11EdgeS000G023082P02U = N3.frac (2382735901094454049981) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382735901094454049981 : Int) * (2382735901094454049981 : Int) * (1563515617557413544393917181292284025000000 : Int) = (5677430374364399912778075703319813246100361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082P02U * q11EdgeS000G023082P02U) = N3.frac (5677430374364399912778075703319813246100361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02U ^ 2) = (q11EdgeS000G023082P02U * q11EdgeS000G023082P02U) := pow_two q11EdgeS000G023082P02U
  have hBridge8 : (q11EdgeS000G023082P02U ^ 2) = N3.frac (5677430374364399912778075703319813246100361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5677430374364399912778075703319813246100361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (5680092941787065085983700703319813246100361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P02U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (5680092941787065085983700703319813246100361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P02LogArgument = N3.frac (5680092941787065085983700703319813246100361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5680092941787065085983700703319813246100361 : Int) * 1563515617557413544393917181292284025000000 = (5680092941787065085983700703319813246100361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082P02U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P02AtanArgument_exact : q11EdgeS000G023082P02U / q11EdgeS000G023082Y = q11EdgeS000G023082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P02U = N3.frac (2382735901094454049981) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382735901094454049981 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (2382735901094454049981 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P02U / q11EdgeS000G023082Y) = N3.frac (2382735901094454049981) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P02AtanArgument = N3.frac (2382735901094454049981) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382735901094454049981 : Int) * 51600071925000000000 = (2382735901094454049981 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P02U / q11EdgeS000G023082Y) = q11EdgeS000G023082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P02LogK : Int := 2
def q11EdgeS000G023082P02LogDown : Rat := ((998603430341 : Rat) / 1099511627776)
def q11EdgeS000G023082P02LogUp : Rat := ((499301715171 : Rat) / 549755813888)
def q11EdgeS000G023082P02LogY : Rat := ((-100908197435 : Rat) / 2098115058117)
theorem q11EdgeS000G023082P02LogK_exact : logRed q11EdgeS000G023082P02LogArgument = q11EdgeS000G023082P02LogK := by
  have hBridge1 : q11EdgeS000G023082P02LogArgument = N3.frac (5680092941787065085983700703319813246100361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-436939888481723708961036125971374676066759 : Int) * 5680092941787065085983700703319813246100361 + (1587358097789599036776496500906101123332898 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P02LogArgument.num = (5680092941787065085983700703319813246100361 : Int) ∧ q11EdgeS000G023082P02LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (-436939888481723708961036125971374676066759) (1587358097789599036776496500906101123332898) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5680092941787065085983700703319813246100361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5680092941787065085983700703319813246100361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5680092941787065085983700703319813246100361 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5680092941787065085983700703319813246100361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (5680092941787065085983700703319813246100361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P02LogArgument / pow2z (2 : Int)) = N3.frac (5680092941787065085983700703319813246100361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6254062470229654177575668725169136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254062470229654177575668725169136099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5680092941787065085983700703319813246100361 : Int) * 3 ≤ (4 : Int) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7975971055557421452351572790717104661698917 rfl
  have hBridge42 : (q11EdgeS000G023082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6254062470229654177575668725169136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254062470229654177575668725169136099999999 rfl
  have hInt45 : (2 : Int) * 6254062470229654177575668725169136100000000 ≤ (5680092941787065085983700703319813246100361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4532153884901886902799764659621167538301083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5680092941787065085983700703319813246100361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G023082P02LogDown_exact : rdn (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK) = q11EdgeS000G023082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogArgument = N3.frac (5680092941787065085983700703319813246100361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5680092941787065085983700703319813246100361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (5680092941787065085983700703319813246100361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK) = N3.frac (5680092941787065085983700703319813246100361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254062470229654177575668725169136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998603430341 : Int) * 6254062470229654177575668725169136100000000 ≤ (5680092941787065085983700703319813246100361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5023491282392214460634234452635997271227136 rfl
  have hInt18 : (5680092941787065085983700703319813246100361 : Int) * 1099511627776 < ((998603430341 : Int)+1) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230571187837439716941434272533138828772863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK)) = N3.frac (998603430341) 1099511627776 := root129_rdn_cert (998603430341 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P02LogDown = N3.frac (998603430341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998603430341 : Int) * 1099511627776 = (998603430341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK)) = q11EdgeS000G023082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P02LogUp_exact : rup (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK) = q11EdgeS000G023082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogArgument = N3.frac (5680092941787065085983700703319813246100361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5680092941787065085983700703319813246100361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (5680092941787065085983700703319813246100361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK) = N3.frac (5680092941787065085983700703319813246100361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254062470229654177575668725169136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998603430342 : Int)-1) * 6254062470229654177575668725169136100000000 < (5680092941787065085983700703319813246100361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5023491282392214460634234452635997271227135 rfl
  have hInt18 : (5680092941787065085983700703319813246100361 : Int) * 1099511627776 ≤ (998603430342 : Int) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1230571187837439716941434272533138828772864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK)) = N3.frac (998603430342) 1099511627776 := root129_rup_cert (998603430342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P02LogUp = N3.frac (499301715171) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998603430342 : Int) * 549755813888 = (499301715171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P02LogArgument / pow2z q11EdgeS000G023082P02LogK)) = q11EdgeS000G023082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P02LogY_exact : logCoordinate q11EdgeS000G023082P02LogDown = q11EdgeS000G023082P02LogY := by
  have hBridge1 : q11EdgeS000G023082P02LogDown = N3.frac (998603430341) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998603430341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100908197435 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P02LogDown - (1 : Rat)) = N3.frac (-100908197435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998603430341 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098115058117 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P02LogDown + (1 : Rat)) = N3.frac (2098115058117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100908197435 : Int) * 1099511627776 * (2098115058117 : Int) = (-100908197435 : Int) * 1099511627776 * (2098115058117 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P02LogDown - (1 : Rat)) / (q11EdgeS000G023082P02LogDown + (1 : Rat))) = N3.frac (-100908197435) (2098115058117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P02LogDown = ((q11EdgeS000G023082P02LogDown - (1 : Rat)) / (q11EdgeS000G023082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P02LogDown = N3.frac (-100908197435) (2098115058117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt23 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100908197435 : Int) * 2098115058117 = (-100908197435 : Int) * 2098115058117 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P02LogDown = q11EdgeS000G023082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P02LogH0 : Rat := ((14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372 : Rat) / 14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397)
def q11EdgeS000G023082P02LogH1 : Rat := ((1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031 : Rat) / 3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973)
def q11EdgeS000G023082P02LogH2 : Rat := ((731041894860271634942305252848650796848821337902258765134050124173900379232 : Rat) / 3649169398525539454196888559173336619780427394703061402743494455600288726785)
def q11EdgeS000G023082P02LogH3 : Rat := ((23727363405086366146130064568106638658367751338959 : Rat) / 165792705447415075431172581419717434203523095062613)
def q11EdgeS000G023082P02LogH4 : Rat := ((598945641319216711464884 : Rat) / 5380328307563369462604731)
def q11EdgeS000G023082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P02LogP1 : Rat := ((10182464309580940579225 : Rat) / 4402086797097302287585689)
def q11EdgeS000G023082P02LogP2 : Rat := ((103682579415889660908554190717640278501600625 : Rat) / 19378368169178385440007184841265674127684517604721)
def q11EdgeS000G023082P02LogP3 : Rat := ((1055744164427587957424874561551655543856175425252503307177122015625 : Rat) / 85305258666830792435771420863792284618243757278772863960237532728318437769)
def q11EdgeS000G023082P02LogP4 : Rat := ((10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625 : Rat) / 375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841)
def q11EdgeS000G023082P02LogP5 : Rat := ((109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625 : Rat) / 1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449)
def q11EdgeS000G023082P02LogP6 : Rat := ((1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625 : Rat) / 7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361)
theorem q11EdgeS000G023082P02LogH6_exact : hsum (q11EdgeS000G023082P02LogY ^ 2) 6 0 = q11EdgeS000G023082P02LogH6 := by
  have hBridge1 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt2 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge6 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge8 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P02LogH5_exact : hsum (q11EdgeS000G023082P02LogY ^ 2) 5 1 = q11EdgeS000G023082P02LogH5 := by
  have hBridge1 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt2 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge6 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge8 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10182464309580940579225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4402086797097302287585689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH6)) = q11EdgeS000G023082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 5 0 q11EdgeS000G023082P02LogH6 q11EdgeS000G023082P02LogH5 q11EdgeS000G023082P02LogH6_exact hBridge32
theorem q11EdgeS000G023082P02LogH4_exact : hsum (q11EdgeS000G023082P02LogY ^ 2) 4 2 = q11EdgeS000G023082P02LogH4 := by
  have hBridge1 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt2 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge6 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge8 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogH4 = N3.frac (598945641319216711464884) (5380328307563369462604731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48422954768070325163442579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10182464309580940579225 : Int) * (1 : Int) * (48422954768070325163442579 : Int) = (10182464309580940579225 : Int) * 4402086797097302287585689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH5) = N3.frac (10182464309580940579225) (48422954768070325163442579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48422954768070325163442579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5380328307563369462604731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48422954768070325163442579 + (10182464309580940579225 : Int) * 9) * (5380328307563369462604731 : Int) = (598945641319216711464884 : Int) * 9 * 48422954768070325163442579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH5)) = N3.frac (598945641319216711464884) (5380328307563369462604731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5380328307563369462604731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5380328307563369462604731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (598945641319216711464884 : Int) * 5380328307563369462604731 = (598945641319216711464884 : Int) * 5380328307563369462604731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH5)) = q11EdgeS000G023082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 4 1 q11EdgeS000G023082P02LogH5 q11EdgeS000G023082P02LogH4 q11EdgeS000G023082P02LogH5_exact hBridge32
theorem q11EdgeS000G023082P02LogH3_exact : hsum (q11EdgeS000G023082P02LogY ^ 2) 3 3 = q11EdgeS000G023082P02LogH3 := by
  have hBridge1 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt2 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge6 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge8 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogH3 = N3.frac (23727363405086366146130064568106638658367751338959) (165792705447415075431172581419717434203523095062613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P02LogH4 = N3.frac (598945641319216711464884) (5380328307563369462604731) := rfl
  have hInt19 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5380328307563369462604731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23684672206773582204453225917102490600503299294659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10182464309580940579225 : Int) * (598945641319216711464884 : Int) * (23684672206773582204453225917102490600503299294659 : Int) = (6098742616111991668119807286306865409207434900 : Int) * 4402086797097302287585689 * 5380328307563369462604731 := rfl
  have hBridge23 : ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH4) = N3.frac (6098742616111991668119807286306865409207434900) (23684672206773582204453225917102490600503299294659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23684672206773582204453225917102490600503299294659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165792705447415075431172581419717434203523095062613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23684672206773582204453225917102490600503299294659 + (6098742616111991668119807286306865409207434900 : Int) * 7) * (165792705447415075431172581419717434203523095062613 : Int) = (23727363405086366146130064568106638658367751338959 : Int) * 7 * 23684672206773582204453225917102490600503299294659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH4)) = N3.frac (23727363405086366146130064568106638658367751338959) (165792705447415075431172581419717434203523095062613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165792705447415075431172581419717434203523095062613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165792705447415075431172581419717434203523095062613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23727363405086366146130064568106638658367751338959 : Int) * 165792705447415075431172581419717434203523095062613 = (23727363405086366146130064568106638658367751338959 : Int) * 165792705447415075431172581419717434203523095062613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH4)) = q11EdgeS000G023082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 3 2 q11EdgeS000G023082P02LogH4 q11EdgeS000G023082P02LogH3 q11EdgeS000G023082P02LogH4_exact hBridge32
theorem q11EdgeS000G023082P02LogH2_exact : hsum (q11EdgeS000G023082P02LogY ^ 2) 2 4 = q11EdgeS000G023082P02LogH2 := by
  have hBridge1 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt2 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge6 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge8 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogH2 = N3.frac (731041894860271634942305252848650796848821337902258765134050124173900379232) (3649169398525539454196888559173336619780427394703061402743494455600288726785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P02LogH3 = N3.frac (23727363405086366146130064568106638658367751338959) (165792705447415075431172581419717434203523095062613) := rfl
  have hInt19 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165792705447415075431172581419717434203523095062613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (729833879705107890839377711834667323956085478940612280548698891120057745357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10182464309580940579225 : Int) * (23727363405086366146130064568106638658367751338959 : Int) * (729833879705107890839377711834667323956085478940612280548698891120057745357 : Int) = (241603031032748820585508202796694578547171792329296917070246610768526775 : Int) * 4402086797097302287585689 * 165792705447415075431172581419717434203523095062613 := rfl
  have hBridge23 : ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH3) = N3.frac (241603031032748820585508202796694578547171792329296917070246610768526775) (729833879705107890839377711834667323956085478940612280548698891120057745357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (729833879705107890839377711834667323956085478940612280548698891120057745357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3649169398525539454196888559173336619780427394703061402743494455600288726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 729833879705107890839377711834667323956085478940612280548698891120057745357 + (241603031032748820585508202796694578547171792329296917070246610768526775 : Int) * 5) * (3649169398525539454196888559173336619780427394703061402743494455600288726785 : Int) = (731041894860271634942305252848650796848821337902258765134050124173900379232 : Int) * 5 * 729833879705107890839377711834667323956085478940612280548698891120057745357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH3)) = N3.frac (731041894860271634942305252848650796848821337902258765134050124173900379232) (3649169398525539454196888559173336619780427394703061402743494455600288726785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3649169398525539454196888559173336619780427394703061402743494455600288726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3649169398525539454196888559173336619780427394703061402743494455600288726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (731041894860271634942305252848650796848821337902258765134050124173900379232 : Int) * 3649169398525539454196888559173336619780427394703061402743494455600288726785 = (731041894860271634942305252848650796848821337902258765134050124173900379232 : Int) * 3649169398525539454196888559173336619780427394703061402743494455600288726785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH3)) = q11EdgeS000G023082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 2 3 q11EdgeS000G023082P02LogH3 q11EdgeS000G023082P02LogH2 q11EdgeS000G023082P02LogH3_exact hBridge32
theorem q11EdgeS000G023082P02LogH1_exact : hsum (q11EdgeS000G023082P02LogY ^ 2) 1 5 = q11EdgeS000G023082P02LogH1 := by
  have hBridge1 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt2 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge6 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge8 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogH1 = N3.frac (1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031) (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P02LogH2 = N3.frac (731041894860271634942305252848650796848821337902258765134050124173900379232) (3649169398525539454196888559173336619780427394703061402743494455600288726785) := rfl
  have hInt19 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3649169398525539454196888559173336619780427394703061402743494455600288726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10182464309580940579225 : Int) * (731041894860271634942305252848650796848821337902258765134050124173900379232 : Int) * (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) = (1488761600644627673336593653071765576152837643417698175851871328694113406951834738325297048131040 : Int) * 4402086797097302287585689 * 3649169398525539454196888559173336619780427394703061402743494455600288726785 := rfl
  have hBridge23 : ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH2) = N3.frac (1488761600644627673336593653071765576152837643417698175851871328694113406951834738325297048131040) (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 + (1488761600644627673336593653071765576152837643417698175851871328694113406951834738325297048131040 : Int) * 3) * (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) = (1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031 : Int) * 3 * 3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH2)) = N3.frac (1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031) (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031 : Int) * 3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 = (1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031 : Int) * 3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH2)) = q11EdgeS000G023082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 1 4 q11EdgeS000G023082P02LogH2 q11EdgeS000G023082P02LogH1 q11EdgeS000G023082P02LogH2_exact hBridge32
theorem q11EdgeS000G023082P02LogH0_exact : hsum (q11EdgeS000G023082P02LogY ^ 2) 0 6 = q11EdgeS000G023082P02LogH0 := by
  have hBridge1 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt2 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge6 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge8 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P02LogH0 = N3.frac (14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372) (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P02LogH1 = N3.frac (1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031) (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973) := rfl
  have hInt19 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10182464309580940579225 : Int) * (1072419456908696696265799070817899235633009532249991812265323526089050455299041923593497041141263031 : Int) * (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) = (10919872844872979561901410802637119611949917760838651411129141803658711125410886679317164031597979804862589579277219130975 : Int) * 4402086797097302287585689 * 3212792085924156205777387431494482410170570083819722342268414964281069025676270266565515232279395973 := rfl
  have hBridge23 : ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH1) = N3.frac (10919872844872979561901410802637119611949917760838651411129141803658711125410886679317164031597979804862589579277219130975) (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 + (10919872844872979561901410802637119611949917760838651411129141803658711125410886679317164031597979804862589579277219130975 : Int) * 1) * (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) = (14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372 : Int) * 1 * 14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH1)) = N3.frac (14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372) (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372 : Int) * 14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 = (14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372 : Int) * 14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P02LogY ^ 2) * q11EdgeS000G023082P02LogH1)) = q11EdgeS000G023082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 0 5 q11EdgeS000G023082P02LogH1 q11EdgeS000G023082P02LogH0 q11EdgeS000G023082P02LogH1_exact hBridge32
theorem q11EdgeS000G023082P02LogP0_exact : (q11EdgeS000G023082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P02LogP0 := by
  have hBridge1 : q11EdgeS000G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P02LogP1_exact : (q11EdgeS000G023082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P02LogP1 := by
  have hBridge1 : q11EdgeS000G023082P02LogP1 = N3.frac (10182464309580940579225) (4402086797097302287585689) := rfl
  have hBridge2 : q11EdgeS000G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt4 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge8 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge10 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10182464309580940579225 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 1 * 4402086797097302287585689 := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogP0 * (q11EdgeS000G023082P02LogY ^ 2)) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10182464309580940579225 : Int) * 4402086797097302287585689 = (10182464309580940579225 : Int) * 4402086797097302287585689 := rfl
  have hBridge19 : (q11EdgeS000G023082P02LogP0 * (q11EdgeS000G023082P02LogY ^ 2)) = q11EdgeS000G023082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 0 q11EdgeS000G023082P02LogP0 q11EdgeS000G023082P02LogP1 q11EdgeS000G023082P02LogP0_exact hBridge19
theorem q11EdgeS000G023082P02LogP2_exact : (q11EdgeS000G023082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P02LogP2 := by
  have hBridge1 : q11EdgeS000G023082P02LogP2 = N3.frac (103682579415889660908554190717640278501600625) (19378368169178385440007184841265674127684517604721) := rfl
  have hBridge2 : q11EdgeS000G023082P02LogP1 = N3.frac (10182464309580940579225) (4402086797097302287585689) := rfl
  have hBridge3 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt4 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge8 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge10 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge9.trans hBridge8
  have hInt11 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19378368169178385440007184841265674127684517604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10182464309580940579225 : Int) * (10182464309580940579225 : Int) * (19378368169178385440007184841265674127684517604721 : Int) = (103682579415889660908554190717640278501600625 : Int) * 4402086797097302287585689 * 4402086797097302287585689 := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogP1 * (q11EdgeS000G023082P02LogY ^ 2)) = N3.frac (103682579415889660908554190717640278501600625) (19378368169178385440007184841265674127684517604721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19378368169178385440007184841265674127684517604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19378368169178385440007184841265674127684517604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103682579415889660908554190717640278501600625 : Int) * 19378368169178385440007184841265674127684517604721 = (103682579415889660908554190717640278501600625 : Int) * 19378368169178385440007184841265674127684517604721 := rfl
  have hBridge19 : (q11EdgeS000G023082P02LogP1 * (q11EdgeS000G023082P02LogY ^ 2)) = q11EdgeS000G023082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 1 q11EdgeS000G023082P02LogP1 q11EdgeS000G023082P02LogP2 q11EdgeS000G023082P02LogP1_exact hBridge19
theorem q11EdgeS000G023082P02LogP3_exact : (q11EdgeS000G023082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P02LogP3 := by
  have hBridge1 : q11EdgeS000G023082P02LogP3 = N3.frac (1055744164427587957424874561551655543856175425252503307177122015625) (85305258666830792435771420863792284618243757278772863960237532728318437769) := rfl
  have hBridge2 : q11EdgeS000G023082P02LogP2 = N3.frac (103682579415889660908554190717640278501600625) (19378368169178385440007184841265674127684517604721) := rfl
  have hBridge3 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt4 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge8 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge10 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge9.trans hBridge8
  have hInt11 : (19378368169178385440007184841265674127684517604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85305258666830792435771420863792284618243757278772863960237532728318437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103682579415889660908554190717640278501600625 : Int) * (10182464309580940579225 : Int) * (85305258666830792435771420863792284618243757278772863960237532728318437769 : Int) = (1055744164427587957424874561551655543856175425252503307177122015625 : Int) * 19378368169178385440007184841265674127684517604721 * 4402086797097302287585689 := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogP2 * (q11EdgeS000G023082P02LogY ^ 2)) = N3.frac (1055744164427587957424874561551655543856175425252503307177122015625) (85305258666830792435771420863792284618243757278772863960237532728318437769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85305258666830792435771420863792284618243757278772863960237532728318437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85305258666830792435771420863792284618243757278772863960237532728318437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1055744164427587957424874561551655543856175425252503307177122015625 : Int) * 85305258666830792435771420863792284618243757278772863960237532728318437769 = (1055744164427587957424874561551655543856175425252503307177122015625 : Int) * 85305258666830792435771420863792284618243757278772863960237532728318437769 := rfl
  have hBridge19 : (q11EdgeS000G023082P02LogP2 * (q11EdgeS000G023082P02LogY ^ 2)) = q11EdgeS000G023082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 2 q11EdgeS000G023082P02LogP2 q11EdgeS000G023082P02LogP3 q11EdgeS000G023082P02LogP2_exact hBridge19
theorem q11EdgeS000G023082P02LogP4_exact : (q11EdgeS000G023082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P02LogP4 := by
  have hBridge1 : q11EdgeS000G023082P02LogP4 = N3.frac (10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625) (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841) := rfl
  have hBridge2 : q11EdgeS000G023082P02LogP3 = N3.frac (1055744164427587957424874561551655543856175425252503307177122015625) (85305258666830792435771420863792284618243757278772863960237532728318437769) := rfl
  have hBridge3 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt4 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge8 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge10 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge9.trans hBridge8
  have hInt11 : (85305258666830792435771420863792284618243757278772863960237532728318437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1055744164427587957424874561551655543856175425252503307177122015625 : Int) * (10182464309580940579225 : Int) * (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 : Int) = (10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625 : Int) * 85305258666830792435771420863792284618243757278772863960237532728318437769 * 4402086797097302287585689 := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogP3 * (q11EdgeS000G023082P02LogY ^ 2)) = N3.frac (10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625) (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625 : Int) * 375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 = (10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625 : Int) * 375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 := rfl
  have hBridge19 : (q11EdgeS000G023082P02LogP3 * (q11EdgeS000G023082P02LogY ^ 2)) = q11EdgeS000G023082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 3 q11EdgeS000G023082P02LogP3 q11EdgeS000G023082P02LogP4 q11EdgeS000G023082P02LogP3_exact hBridge19
theorem q11EdgeS000G023082P02LogP5_exact : (q11EdgeS000G023082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P02LogP5 := by
  have hBridge1 : q11EdgeS000G023082P02LogP5 = N3.frac (109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625) (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449) := rfl
  have hBridge2 : q11EdgeS000G023082P02LogP4 = N3.frac (10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625) (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841) := rfl
  have hBridge3 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt4 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge8 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge10 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge9.trans hBridge8
  have hInt11 : (375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10750077274332266417832973360357797502388277183282001179874908428592408191550687000390625 : Int) * (10182464309580940579225 : Int) * (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 : Int) = (109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625 : Int) * 375521152900226050025928401083770671318638061745162351693710839980904171832291329858306975201487841 * 4402086797097302287585689 := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogP4 * (q11EdgeS000G023082P02LogY ^ 2)) = N3.frac (109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625) (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625 : Int) * 1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 = (109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625 : Int) * 1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 := rfl
  have hBridge19 : (q11EdgeS000G023082P02LogP4 * (q11EdgeS000G023082P02LogY ^ 2)) = q11EdgeS000G023082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 4 q11EdgeS000G023082P02LogP4 q11EdgeS000G023082P02LogP5 q11EdgeS000G023082P02LogP4_exact hBridge19
theorem q11EdgeS000G023082P02LogP6_exact : (q11EdgeS000G023082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P02LogP6 := by
  have hBridge1 : q11EdgeS000G023082P02LogP6 = N3.frac (1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625) (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361) := rfl
  have hBridge2 : q11EdgeS000G023082P02LogP5 = N3.frac (109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625) (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449) := rfl
  have hBridge3 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hInt4 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge8 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge10 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge9.trans hBridge8
  have hInt11 : (1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109462278171125460725127628443073971951188228213050732563877841410739134234374413912144898977656732488759765625 : Int) * (10182464309580940579225 : Int) * (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 : Int) = (1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625 : Int) * 1653076709212842420348608208083667100924943335835231316859348392367276767793119781831523726649243570950674283730776579107449 * 4402086797097302287585689 := rfl
  have hBridge15 : (q11EdgeS000G023082P02LogP5 * (q11EdgeS000G023082P02LogY ^ 2)) = N3.frac (1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625) (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625 : Int) * 7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 = (1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625 : Int) * 7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 := rfl
  have hBridge19 : (q11EdgeS000G023082P02LogP5 * (q11EdgeS000G023082P02LogY ^ 2)) = q11EdgeS000G023082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02LogY ^ 2) 5 q11EdgeS000G023082P02LogP5 q11EdgeS000G023082P02LogP6 q11EdgeS000G023082P02LogP5_exact hBridge19
def q11EdgeS000G023082P02LogPositive : QI := ⟨((177300470575 : Rat) / 137438953472), ((1418403764603 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P02LogPositive_exact : logPos q11EdgeS000G023082P02LogArgument q11EdgeS000G023082P02LogK = q11EdgeS000G023082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P02LogArgument q11EdgeS000G023082P02LogK q11EdgeS000G023082P02LogDown q11EdgeS000G023082P02LogUp q11EdgeS000G023082P02LogY q11EdgeS000G023082P02LogH0 q11EdgeS000G023082P02LogP6 q11EdgeS000G023082P02LogPositive
    q11EdgeS000G023082P02LogDown_exact q11EdgeS000G023082P02LogUp_exact q11EdgeS000G023082P02LogY_exact q11EdgeS000G023082P02LogH0_exact q11EdgeS000G023082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P02LogDown = N3.frac (998603430341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P02LogUp = N3.frac (499301715171) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G023082P02LogY = N3.frac (-100908197435) (2098115058117) := rfl
  have hBridge7 : q11EdgeS000G023082P02LogH0 = N3.frac (14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372) (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397) := rfl
  have hBridge8 : q11EdgeS000G023082P02LogP6 = N3.frac (1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625) (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998603430341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998603430340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098115058117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098115058116 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100908197435 : Int) * 1 < (0 : Int) * 2098115058117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100908197434 rfl
  have hBridge16 : q11EdgeS000G023082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082P02LogY) = N3.frac (100908197435) (2098115058117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100908197435) (2098115058117))
  have hInt18 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100908197435 : Int) * (14153909496110302575877771635518455649747576235462262140096665387612582168910991242349020158697348531271742572609254618161372 : Int) * (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 : Int) = (-1428245493910619776864263248624739181291019630680739996524599940918341244790630823224510859352627078004576271153349488117613262466480820 : Int) * 2098115058117 * 14142989623265429596315870224715818530135626317701423488685536245808923457785580355669702994665750551466879983029977399030397 := rfl
  have hBridge22 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0) = N3.frac (-1428245493910619776864263248624739181291019630680739996524599940918341244790630823224510859352627078004576271153349488117613262466480820) (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1428245493910619776864263248624739181291019630680739996524599940918341244790630823224510859352627078004576271153349488117613262466480820 : Int) * (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 : Int) = (-2856490987821239553728526497249478362582039261361479993049199881836682489581261646449021718705254156009152542306698976235226524932961640 : Int) * 1 * 29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) = N3.frac (-2856490987821239553728526497249478362582039261361479993049199881836682489581261646449021718705254156009152542306698976235226524932961640) (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15267956330178508508661617798668638316480159887415227162248121406843463708971617857138564230869559845298431445939456325449820547519623361149035496771041868529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100908197435 : Int) * (1114595740722905877478815034915214590619611202125180625063081362080783206152374994380700994400041622894566069657008552169062744140625 : Int) * (15267956330178508508661617798668638316480159887415227162248121406843463708971617857138564230869559845298431445939456325449820547519623361149035496771041868529237 : Int) = (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875 : Int) * 2098115058117 * 7276987156214910026819164712143634996570028235704380449983267263789601684994071693085507535964005012917953548869699671271348211248039010276725697361 := rfl
  have hBridge32 : ((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) = N3.frac (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875) (15267956330178508508661617798668638316480159887415227162248121406843463708971617857138564230869559845298431445939456325449820547519623361149035496771041868529237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098115058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100908197435 : Int) * (-100908197435 : Int) * (4402086797097302287585689 : Int) = (10182464309580940579225 : Int) * 2098115058117 * 2098115058117 := rfl
  have hBridge37 : (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) = N3.frac (10182464309580940579225) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082P02LogY ^ 2) = (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogY) := pow_two q11EdgeS000G023082P02LogY
  have hBridge39 : (q11EdgeS000G023082P02LogY ^ 2) = N3.frac (10182464309580940579225) (4402086797097302287585689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4402086797097302287585689 - (10182464309580940579225 : Int) * 1) * (4402086797097302287585689 : Int) = (4391904332787721347006464 : Int) * 1 * 4402086797097302287585689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2)) = N3.frac (4391904332787721347006464) (4402086797097302287585689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15267956330178508508661617798668638316480159887415227162248121406843463708971617857138564230869559845298431445939456325449820547519623361149035496771041868529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4402086797097302287585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15232640029619692720948084642325563718149832606750508642954855546583898932034492786916986686977659655002586452636411693509575771129759769667791999177197524877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4391904332787721347006464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875 : Int) * 4402086797097302287585689 * (15232640029619692720948084642325563718149832606750508642954855546583898932034492786916986686977659655002586452636411693509575771129759769667791999177197524877312 : Int) = (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875 : Int) * 15267956330178508508661617798668638316480159887415227162248121406843463708971617857138564230869559845298431445939456325449820547519623361149035496771041868529237 * (4391904332787721347006464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))) = N3.frac (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875) (15232640029619692720948084642325563718149832606750508642954855546583898932034492786916986686977659655002586452636411693509575771129759769667791999177197524877312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15232640029619692720948084642325563718149832606750508642954855546583898932034492786916986686977659655002586452636411693509575771129759769667791999177197524877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875 : Int) * (7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 : Int) = (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875 : Int) * 1 * 15232640029619692720948084642325563718149832606750508642954855546583898932034492786916986686977659655002586452636411693509575771129759769667791999177197524877312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2)))) = N3.frac (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875) (7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G023082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G023082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G023082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499301715171 : Int) * 1099511627776 - (998603430341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G023082P02LogUp - q11EdgeS000G023082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998603430341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998603430341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998603430341 : Int) = (1 : Int) * 1099511627776 * (998603430341 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082P02LogUp - q11EdgeS000G023082P02LogDown) / q11EdgeS000G023082P02LogDown) = N3.frac (1) (998603430341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2856490987821239553728526497249478362582039261361479993049199881836682489581261646449021718705254156009152542306698976235226524932961640 : Int) * 7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 - (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875 : Int) * 29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449) * (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) = (-5132223468810483582594561566684066074661294521096081711843961397714521613056396289044228072961749767318951718391503345361363243443420145861637806522613861731245 : Int) * 29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 * 7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) = N3.frac (-5132223468810483582594561566684066074661294521096081711843961397714521613056396289044228072961749767318951718391503345361363243443420145861637806522613861731245) (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5132223468810483582594561566684066074661294521096081711843961397714521613056396289044228072961749767318951718391503345361363243443420145861637806522613861731245 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592) * (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 : Int) = (32795432545803870741705671885106568863793973615193636645526990052819166754397328229316183499564747878201287102067474446994047034120904576216095490482147563419287564186854915439 : Int) * 53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) + ((q11EdgeS000G023082P02LogK : Rat) * L2.lo)) = N3.frac (32795432545803870741705671885106568863793973615193636645526990052819166754397328229316183499564747878201287102067474446994047034120904576216095490482147563419287564186854915439) (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2856490987821239553728526497249478362582039261361479993049199881836682489581261646449021718705254156009152542306698976235226524932961640 : Int) * 7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 + (112471847065077055911554187573070892395636426166985418098902123414316394185856162627124791496620229455262689145601381713759280884645076904296875 : Int) * 29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449) * (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) = (-5132223468810482007988702655605283312902668498103588172933995059918668228426668488614709470975472987571870765708290971683715205024076153231705421491537201574995 : Int) * 29673619495365674752791243905619059445164735127456316848817082772312699438308997524060512429109260159280357695195605004319857901104582449 * 7616320014809846360474042321162781859074916303375254321477427773291949466017246393458493343488829827501293226318205846754787885564879884833895999588598762438656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) = N3.frac (-5132223468810482007988702655605283312902668498103588172933995059918668228426668488614709470975472987571870765708290971683715205024076153231705421491537201574995) (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998603430341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5132223468810482007988702655605283312902668498103588172933995059918668228426668488614709470975472987571870765708290971683715205024076153231705421491537201574995 : Int) * 998603430341 + (1 : Int) * 53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592) * (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) = (-5132223468757093206705030574401250079652544231581459324208149162478852161115477331070813852640033214896508688982587571665589309420951112094716216311134453478483 : Int) * 53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 * 998603430341 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) + ((q11EdgeS000G023082P02LogUp - q11EdgeS000G023082P02LogDown) / q11EdgeS000G023082P02LogDown)) = N3.frac (-5132223468757093206705030574401250079652544231581459324208149162478852161115477331070813852640033214896508688982587571665589309420951112094716216311134453478483) (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5132223468757093206705030574401250079652544231581459324208149162478852161115477331070813852640033214896508688982587571665589309420951112094716216311134453478483 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592) * (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 : Int) = (32795432545829329256871076907007772898625681990175946622897662785879489998702749556334683595335563728426193039366134435054422266431640238495934348423483111171876095678249140881 : Int) * 53314240103668924523318296248139473013524414123626780250341994413043646262120724754209453404421808792509052584227440927283515198954159193837271997120191337070592 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) + ((q11EdgeS000G023082P02LogUp - q11EdgeS000G023082P02LogDown) / q11EdgeS000G023082P02LogDown)) + ((q11EdgeS000G023082P02LogK : Rat) * L2.hi)) = N3.frac (32795432545829329256871076907007772898625681990175946622897662785879489998702749556334683595335563728426193039366134435054422266431640238495934348423483111171876095678249140881) (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418403764600 : Int) * 25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 ≤ (32795432545803870741705671885106568863793973615193636645526990052819166754397328229316183499564747878201287102067474446994047034120904576216095490482147563419287564186854915439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23277476909631025883677011612407785237957126391916885951531804361897191948962504795115504141322206512948178449505612260888731790866224385141801173220460493322929896281723633664 rfl
  have hInt115 : (32795432545803870741705671885106568863793973615193636645526990052819166754397328229316183499564747878201287102067474446994047034120904576216095490482147563419287564186854915439 : Int) * 1099511627776 < ((1418403764600 : Int)+1) * 25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144733833161544479996339793756132786832881258280515214593490520421136079773955296575252372474508647664429785008357602661223195207345481914698306607511602677070103718276366335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) + ((q11EdgeS000G023082P02LogK : Rat) * L2.lo))) = N3.frac (1418403764600) 1099511627776 := root129_rdn_cert (1418403764600 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418403764603 : Int)-1) * 25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 < (32795432545829329256871076907007772898625681990175946622897662785879489998702749556334683595335563728426193039366134435054422266431640238495934348423483111171876095678249140881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424988874320342669248087392190626784108549514956184870615954944243661663106633778715620030056519007459597716301569177119939692078110573083474638425711078975231647741856710655 rfl
  have hInt119 : (32795432545829329256871076907007772898625681990175946622897662785879489998702749556334683595335563728426193039366134435054422266431640238495934348423483111171876095678249140881 : Int) * 1099511627776 ≤ (1418403764603 : Int) * 25422210742792570363673351406163918024790007650197401166125294882318328028736460091690756513796715160612608234513969863549954986073569867056499479827972096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24997221868472227694425264013973291240681458135241216295509339938074666365629826312975136483740196153153010518212400686430015293995459293973024841402261017024768352258143289344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) + ((q11EdgeS000G023082P02LogUp - q11EdgeS000G023082P02LogDown) / q11EdgeS000G023082P02LogDown)) + ((q11EdgeS000G023082P02LogK : Rat) * L2.hi))) = N3.frac (1418403764603) 1099511627776 := root129_rup_cert (1418403764603 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082P02LogPositive.lo = N3.frac (177300470575) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G023082P02LogPositive.hi = N3.frac (1418403764603) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418403764600 : Int) * 137438953472 = (177300470575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) + ((q11EdgeS000G023082P02LogK : Rat) * L2.lo))) = q11EdgeS000G023082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418403764603 : Int) * 1099511627776 = (1418403764603 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082P02LogY * q11EdgeS000G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P02LogY) * q11EdgeS000G023082P02LogP6) / ((1 : Rat) - (q11EdgeS000G023082P02LogY ^ 2))))) + ((q11EdgeS000G023082P02LogUp - q11EdgeS000G023082P02LogDown) / q11EdgeS000G023082P02LogDown)) + ((q11EdgeS000G023082P02LogK : Rat) * L2.hi))) = q11EdgeS000G023082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082P02LogValue : QI := ⟨((177300470575 : Rat) / 137438953472), ((1418403764603 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P02LogValue_exact : logI q11EdgeS000G023082P02LogArgument = q11EdgeS000G023082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P02LogArgument q11EdgeS000G023082P02LogK q11EdgeS000G023082P02LogPositive q11EdgeS000G023082P02LogValue q11EdgeS000G023082P02LogK_exact q11EdgeS000G023082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P02LogArgument = N3.frac (5680092941787065085983700703319813246100361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (5680092941787065085983700703319813246100361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5680092941787065085983700703319813246100360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P02LogPositive.lo = N3.frac (177300470575) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G023082P02LogPositive.hi = N3.frac (1418403764603) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082P02LogValue.lo = N3.frac (177300470575) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G023082P02LogValue.hi = N3.frac (1418403764603) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (177300470575 : Int) * 137438953472 = (177300470575 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G023082P02LogPositive.lo = q11EdgeS000G023082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418403764603 : Int) * 1099511627776 = (1418403764603 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082P02LogPositive.hi = q11EdgeS000G023082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P02AtanMagnitude : Rat := ((2382735901094454049981 : Rat) / 51600071925000000000)
def q11EdgeS000G023082P02AtanReduced : Rat := ((51600071925000000000 : Rat) / 2382735901094454049981)
def q11EdgeS000G023082P02AtanRatio : Rat := ((51600071925000000000 : Rat) / 2382735901094454049981)
def q11EdgeS000G023082P02AtanDown : Rat := ((5952703261 : Rat) / 274877906944)
def q11EdgeS000G023082P02AtanUp : Rat := ((23810813045 : Rat) / 1099511627776)
def q11EdgeS000G023082P02AtanIndex : Nat := 0
theorem q11EdgeS000G023082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P02AtanArgument = q11EdgeS000G023082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P02AtanArgument = N3.frac (2382735901094454049981) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (2382735901094454049981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382735901094454049981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P02AtanMagnitude = N3.frac (2382735901094454049981) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382735901094454049981 : Int) * 51600071925000000000 = (2382735901094454049981 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082P02AtanArgument = q11EdgeS000G023082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P02AtanMagnitude = q11EdgeS000G023082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P02AtanMagnitude = N3.frac (2382735901094454049981) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (2382735901094454049981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2331135829169454049980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (2382735901094454049981 : Int) = (51600071925000000000 : Int) * 1 * (2382735901094454049981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P02AtanMagnitude) = N3.frac (51600071925000000000) (2382735901094454049981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P02AtanReduced = N3.frac (51600071925000000000) (2382735901094454049981) := rfl
  have hInt14 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 2382735901094454049981 = (51600071925000000000 : Int) * 2382735901094454049981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P02AtanMagnitude) = q11EdgeS000G023082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P02AtanIndex_exact : atIdx q11EdgeS000G023082P02AtanReduced = q11EdgeS000G023082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P02AtanReduced = N3.frac (51600071925000000000) (2382735901094454049981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382735901094454049981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382735901094454049980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 2382735901094454049981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969935325694454049980 rfl
  have hBridge13 : q11EdgeS000G023082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P02AtanIndex]
theorem q11EdgeS000G023082P02AtanRatio_exact : (q11EdgeS000G023082P02AtanReduced - (q11EdgeS000G023082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P02AtanReduced * ((q11EdgeS000G023082P02AtanIndex : Rat) / 4)) = q11EdgeS000G023082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P02AtanReduced = N3.frac (51600071925000000000) (2382735901094454049981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 2382735901094454049981) * (2382735901094454049981 : Int) = (51600071925000000000 : Int) * 2382735901094454049981 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P02AtanReduced - ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (2382735901094454049981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382735901094454049981 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P02AtanReduced * ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P02AtanReduced * ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (2382735901094454049981 : Int) = (51600071925000000000 : Int) * 2382735901094454049981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P02AtanReduced - ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P02AtanReduced * ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (2382735901094454049981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P02AtanRatio = N3.frac (51600071925000000000) (2382735901094454049981) := rfl
  have hInt35 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382735901094454049981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 2382735901094454049981 = (51600071925000000000 : Int) * 2382735901094454049981 := rfl
  have hBridge38 : ((q11EdgeS000G023082P02AtanReduced - ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P02AtanReduced * ((q11EdgeS000G023082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P02AtanDown_exact : rdn q11EdgeS000G023082P02AtanRatio = q11EdgeS000G023082P02AtanDown := by
  have hBridge1 : q11EdgeS000G023082P02AtanRatio = N3.frac (51600071925000000000) (2382735901094454049981) := rfl
  have hInt2 : 0 < (2382735901094454049981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23810813044 : Int) * 2382735901094454049981 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1428507419453777247836 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((23810813044 : Int)+1) * 2382735901094454049981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954228481640676802144 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P02AtanRatio) = N3.frac (23810813044) 1099511627776 := root129_rdn_cert (23810813044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23810813044 : Int) * 274877906944 = (5952703261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P02AtanRatio) = q11EdgeS000G023082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P02AtanUp_exact : rup q11EdgeS000G023082P02AtanRatio = q11EdgeS000G023082P02AtanUp := by
  have hBridge1 : q11EdgeS000G023082P02AtanRatio = N3.frac (51600071925000000000) (2382735901094454049981) := rfl
  have hInt2 : 0 < (2382735901094454049981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23810813045 : Int)-1) * 2382735901094454049981 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1428507419453777247835 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (23810813045 : Int) * 2382735901094454049981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954228481640676802145 rfl
  have hBridge5 : (rup q11EdgeS000G023082P02AtanRatio) = N3.frac (23810813045) 1099511627776 := root129_rup_cert (23810813045 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P02AtanUp = N3.frac (23810813045) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23810813045 : Int) * 1099511627776 = (23810813045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P02AtanRatio) = q11EdgeS000G023082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P02AtanH0 : Rat := ((8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G023082P02AtanH1 : Rat := ((37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G023082P02AtanH2 : Rat := ((298831788518694089024351391494854634775850362977808030214967148018675133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G023082P02AtanH3 : Rat := ((564984008046355494037895076871264901482800811375 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G023082P02AtanH4 : Rat := ((830817588900035877303407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G023082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P02AtanP1 : Rat := ((35434676113520034121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G023082P02AtanP2 : Rat := ((1255616271270067270059957738833004242641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G023082P02AtanP3 : Rat := ((44492355895320544170239931552411847672749867661544083153561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G023082P02AtanP4 : Rat := ((1576572220678147158176604495259815503431743037284911665100211080373906002654881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G023082P02AtanP5 : Rat := ((55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G023082P02AtanP6 : Rat := ((1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G023082P02AtanH6_exact : hsum (-q11EdgeS000G023082P02AtanDown ^ 2) 6 0 = q11EdgeS000G023082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge8 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (-35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P02AtanH5_exact : hsum (-q11EdgeS000G023082P02AtanDown ^ 2) 5 1 = q11EdgeS000G023082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge8 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (-35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-35434676113520034121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH6)) = q11EdgeS000G023082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P02AtanDown ^ 2) 5 0 q11EdgeS000G023082P02AtanH6 q11EdgeS000G023082P02AtanH5 q11EdgeS000G023082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b47c59d190d87748 : q11EdgeS000G023082P02AtanH4 = N3.frac (830817588900035877303407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanH4_exact : hsum (-q11EdgeS000G023082P02AtanDown ^ 2) 4 2 = q11EdgeS000G023082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge8 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (-35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P02AtanH4 = N3.frac (830817588900035877303407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b47c59d190d87748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35434676113520034121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-35434676113520034121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH5) = N3.frac (-35434676113520034121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-35434676113520034121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830817588900035877303407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH5)) = N3.frac (830817588900035877303407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830817588900035877303407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830817588900035877303407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH5)) = q11EdgeS000G023082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P02AtanDown ^ 2) 4 1 q11EdgeS000G023082P02AtanH5 q11EdgeS000G023082P02AtanH4 q11EdgeS000G023082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0395587e05f04da : q11EdgeS000G023082P02AtanH3 = N3.frac (564984008046355494037895076871264901482800811375) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanH3_exact : hsum (-q11EdgeS000G023082P02AtanDown ^ 2) 3 3 = q11EdgeS000G023082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge8 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (-35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P02AtanH3 = N3.frac (564984008046355494037895076871264901482800811375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b0395587e05f04da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P02AtanH4 = N3.frac (830817588900035877303407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b47c59d190d87748
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35434676113520034121 : Int) * (830817588900035877303407 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-29439752172088408740881004390738932109550247 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH4) = N3.frac (-29439752172088408740881004390738932109550247) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-29439752172088408740881004390738932109550247 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564984008046355494037895076871264901482800811375 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH4)) = N3.frac (564984008046355494037895076871264901482800811375) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564984008046355494037895076871264901482800811375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564984008046355494037895076871264901482800811375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH4)) = q11EdgeS000G023082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P02AtanDown ^ 2) 3 2 q11EdgeS000G023082P02AtanH4 q11EdgeS000G023082P02AtanH3 q11EdgeS000G023082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e8d10f8571cb272 : q11EdgeS000G023082P02AtanH2 = N3.frac (298831788518694089024351391494854634775850362977808030214967148018675133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanH2_exact : hsum (-q11EdgeS000G023082P02AtanDown ^ 2) 2 4 = q11EdgeS000G023082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge8 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (-35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P02AtanH2 = N3.frac (298831788518694089024351391494854634775850362977808030214967148018675133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0e8d10f8571cb272
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P02AtanH3 = N3.frac (564984008046355494037895076871264901482800811375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b0395587e05f04da
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35434676113520034121 : Int) * (564984008046355494037895076871264901482800811375 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-20020025334441003783294358003806026687658875864367491101936484926375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH3) = N3.frac (-20020025334441003783294358003806026687658875864367491101936484926375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-20020025334441003783294358003806026687658875864367491101936484926375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298831788518694089024351391494854634775850362977808030214967148018675133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH3)) = N3.frac (298831788518694089024351391494854634775850362977808030214967148018675133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298831788518694089024351391494854634775850362977808030214967148018675133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298831788518694089024351391494854634775850362977808030214967148018675133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH3)) = q11EdgeS000G023082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P02AtanDown ^ 2) 2 3 q11EdgeS000G023082P02AtanH3 q11EdgeS000G023082P02AtanH2 q11EdgeS000G023082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2d2ab80e1dd0f4a : q11EdgeS000G023082P02AtanH1 = N3.frac (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanH1_exact : hsum (-q11EdgeS000G023082P02AtanDown ^ 2) 1 5 = q11EdgeS000G023082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge8 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (-35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P02AtanH1 = N3.frac (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d2d2ab80e1dd0f4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P02AtanH2 = N3.frac (298831788518694089024351391494854634775850362977808030214967148018675133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0e8d10f8571cb272
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-35434676113520034121 : Int) * (298831788518694089024351391494854634775850362977808030214967148018675133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-10589007638583839816774656700174711212770317572290549132896573996476664895085966643374213093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH2) = N3.frac (-10589007638583839816774656700174711212770317572290549132896573996476664895085966643374213093) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-10589007638583839816774656700174711212770317572290549132896573996476664895085966643374213093 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH2)) = N3.frac (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH2)) = q11EdgeS000G023082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P02AtanDown ^ 2) 1 4 q11EdgeS000G023082P02AtanH2 q11EdgeS000G023082P02AtanH1 q11EdgeS000G023082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f33a03cc04701596 : q11EdgeS000G023082P02AtanH0 = N3.frac (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanH0_exact : hsum (-q11EdgeS000G023082P02AtanDown ^ 2) 0 6 = q11EdgeS000G023082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge8 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (-35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P02AtanH0 = N3.frac (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f33a03cc04701596
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P02AtanH1 = N3.frac (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d2d2ab80e1dd0f4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-35434676113520034121 : Int) * (37633835835022719034424101665105133705018365597374211362622978930072489754731376363625809295387 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1333542783723413829719742480692081113381513052238453641935636790432371803172718898439667503607921414100571207899827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH1) = N3.frac (-1333542783723413829719742480692081113381513052238453641935636790432371803172718898439667503607921414100571207899827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1333542783723413829719742480692081113381513052238453641935636790432371803172718898439667503607921414100571207899827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH1)) = N3.frac (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P02AtanDown ^ 2)) * q11EdgeS000G023082P02AtanH1)) = q11EdgeS000G023082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P02AtanDown ^ 2) 0 5 q11EdgeS000G023082P02AtanH1 q11EdgeS000G023082P02AtanH0 q11EdgeS000G023082P02AtanH1_exact hBridge33
theorem q11EdgeS000G023082P02AtanP0_exact : (q11EdgeS000G023082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e19e84cc87b9314 : q11EdgeS000G023082P02AtanP1 = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanP1_exact : (q11EdgeS000G023082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P02AtanP1 = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e19e84cc87b9314
  have hBridge2 : q11EdgeS000G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge10 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35434676113520034121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02AtanP0 * (q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35434676113520034121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (35434676113520034121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P02AtanP0 * (q11EdgeS000G023082P02AtanDown ^ 2)) = q11EdgeS000G023082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02AtanDown ^ 2) 0 q11EdgeS000G023082P02AtanP0 q11EdgeS000G023082P02AtanP1 q11EdgeS000G023082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2079dc631ae5905 : q11EdgeS000G023082P02AtanP2 = N3.frac (1255616271270067270059957738833004242641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanP2_exact : (q11EdgeS000G023082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P02AtanP2 = N3.frac (1255616271270067270059957738833004242641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2079dc631ae5905
  have hBridge2 : q11EdgeS000G023082P02AtanP1 = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e19e84cc87b9314
  have hBridge3 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge10 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35434676113520034121 : Int) * (35434676113520034121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1255616271270067270059957738833004242641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02AtanP1 * (q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (1255616271270067270059957738833004242641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1255616271270067270059957738833004242641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1255616271270067270059957738833004242641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P02AtanP1 * (q11EdgeS000G023082P02AtanDown ^ 2)) = q11EdgeS000G023082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02AtanDown ^ 2) 1 q11EdgeS000G023082P02AtanP1 q11EdgeS000G023082P02AtanP2 q11EdgeS000G023082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c1c89de5ef70c7a : q11EdgeS000G023082P02AtanP3 = N3.frac (44492355895320544170239931552411847672749867661544083153561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanP3_exact : (q11EdgeS000G023082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P02AtanP3 = N3.frac (44492355895320544170239931552411847672749867661544083153561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8c1c89de5ef70c7a
  have hBridge2 : q11EdgeS000G023082P02AtanP2 = N3.frac (1255616271270067270059957738833004242641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2079dc631ae5905
  have hBridge3 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge10 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1255616271270067270059957738833004242641 : Int) * (35434676113520034121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (44492355895320544170239931552411847672749867661544083153561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02AtanP2 * (q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (44492355895320544170239931552411847672749867661544083153561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44492355895320544170239931552411847672749867661544083153561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (44492355895320544170239931552411847672749867661544083153561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P02AtanP2 * (q11EdgeS000G023082P02AtanDown ^ 2)) = q11EdgeS000G023082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02AtanDown ^ 2) 2 q11EdgeS000G023082P02AtanP2 q11EdgeS000G023082P02AtanP3 q11EdgeS000G023082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5599df38cb508ab2 : q11EdgeS000G023082P02AtanP4 = N3.frac (1576572220678147158176604495259815503431743037284911665100211080373906002654881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanP4_exact : (q11EdgeS000G023082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P02AtanP4 = N3.frac (1576572220678147158176604495259815503431743037284911665100211080373906002654881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5599df38cb508ab2
  have hBridge2 : q11EdgeS000G023082P02AtanP3 = N3.frac (44492355895320544170239931552411847672749867661544083153561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8c1c89de5ef70c7a
  have hBridge3 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge10 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44492355895320544170239931552411847672749867661544083153561 : Int) * (35434676113520034121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1576572220678147158176604495259815503431743037284911665100211080373906002654881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02AtanP3 * (q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (1576572220678147158176604495259815503431743037284911665100211080373906002654881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1576572220678147158176604495259815503431743037284911665100211080373906002654881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1576572220678147158176604495259815503431743037284911665100211080373906002654881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P02AtanP3 * (q11EdgeS000G023082P02AtanDown ^ 2)) = q11EdgeS000G023082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02AtanDown ^ 2) 3 q11EdgeS000G023082P02AtanP3 q11EdgeS000G023082P02AtanP4 q11EdgeS000G023082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd95b2a61ad04b9e : q11EdgeS000G023082P02AtanP5 = N3.frac (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanP5_exact : (q11EdgeS000G023082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P02AtanP5 = N3.frac (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dd95b2a61ad04b9e
  have hBridge2 : q11EdgeS000G023082P02AtanP4 = N3.frac (1576572220678147158176604495259815503431743037284911665100211080373906002654881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5599df38cb508ab2
  have hBridge3 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge10 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1576572220678147158176604495259815503431743037284911665100211080373906002654881 : Int) * (35434676113520034121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02AtanP4 * (q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P02AtanP4 * (q11EdgeS000G023082P02AtanDown ^ 2)) = q11EdgeS000G023082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02AtanDown ^ 2) 4 q11EdgeS000G023082P02AtanP4 q11EdgeS000G023082P02AtanP5 q11EdgeS000G023082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_27b20622457701f3 : q11EdgeS000G023082P02AtanP6 = N3.frac (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanP6_exact : (q11EdgeS000G023082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P02AtanP6 = N3.frac (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_27b20622457701f3
  have hBridge2 : q11EdgeS000G023082P02AtanP5 = N3.frac (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dd95b2a61ad04b9e
  have hBridge3 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5952703261 : Int) * (5952703261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35434676113520034121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P02AtanDown ^ 2) = (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanDown) := pow_two q11EdgeS000G023082P02AtanDown
  have hBridge10 : (q11EdgeS000G023082P02AtanDown ^ 2) = N3.frac (35434676113520034121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55865326009303177115912738224942424629696941351183026728533834585306204786878930912984807707194601 : Int) * (35434676113520034121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P02AtanP5 * (q11EdgeS000G023082P02AtanDown ^ 2)) = N3.frac (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P02AtanP5 * (q11EdgeS000G023082P02AtanDown ^ 2)) = q11EdgeS000G023082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P02AtanDown ^ 2) 5 q11EdgeS000G023082P02AtanP5 q11EdgeS000G023082P02AtanP6 q11EdgeS000G023082P02AtanP5_exact hBridge19
def q11EdgeS000G023082P02AtanSeries : QI := ⟨((49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Rat) / (45045 * 2 ^ 494)), ((49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G023082P02AtanShifted : QI := ⟨((49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Rat) / (45045 * 2 ^ 494)), ((49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G023082P02AtanPositive : QI := ⟨((68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G023082P02AtanValue : QI := ⟨((53228179197 : Rat) / 34359738368), ((851650867153 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4f4c587b2b2b3edf : q11EdgeS000G023082P02AtanSeries.lo = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51c77e7c8c58e7cb : q11EdgeS000G023082P02AtanSeries.hi = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanSeries_exact : atser q11EdgeS000G023082P02AtanRatio = q11EdgeS000G023082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P02AtanRatio q11EdgeS000G023082P02AtanDown q11EdgeS000G023082P02AtanUp q11EdgeS000G023082P02AtanH0 q11EdgeS000G023082P02AtanP6 q11EdgeS000G023082P02AtanSeries
    q11EdgeS000G023082P02AtanDown_exact q11EdgeS000G023082P02AtanUp_exact q11EdgeS000G023082P02AtanH0_exact q11EdgeS000G023082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P02AtanDown = N3.frac (5952703261) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G023082P02AtanUp = N3.frac (23810813045) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P02AtanH0 = N3.frac (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f33a03cc04701596
  have hBridge7 : q11EdgeS000G023082P02AtanP6 = N3.frac (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_27b20622457701f3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5952703261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5952703261 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5952703261 : Int) * (8531663424122955990579459879206659283549199522707934840385616653566531749336691954135962368319906622048084802942920013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (50786460686531146190081836102572146810099243652763167274938974751181400824736560782337605627271191240281128905282862358247262393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanH0) = N3.frac (50786460686531146190081836102572146810099243652763167274938974751181400824736560782337605627271191240281128905282862358247262393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5952703261 : Int) * (1979569733115864781629867752905770350761736112193840340900569421507135633839634220767510624364780608259630882706980721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11783791205695707976443166667720921392696500389077735261392171272162409822326492577009954416508375580336668290146152645360831181 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanP6) = N3.frac (11783791205695707976443166667720921392696500389077735261392171272162409822326492577009954416508375580336668290146152645360831181) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11783791205695707976443166667720921392696500389077735261392171272162409822326492577009954416508375580336668290146152645360831181 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11783791205695707976443166667720921392696500389077735261392171272162409822326492577009954416508375580336668290146152645360831181 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanP6) / (13 : Rat)) = N3.frac (11783791205695707976443166667720921392696500389077735261392171272162409822326492577009954416508375580336668290146152645360831181) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((50786460686531146190081836102572146810099243652763167274938974751181400824736560782337605627271191240281128905282862358247262393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11783791205695707976443166667720921392696500389077735261392171272162409822326492577009954416508375580336668290146152645360831181 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanH0) - ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanP6) / (13 : Rat))) = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((50786460686531146190081836102572146810099243652763167274938974751181400824736560782337605627271191240281128905282862358247262393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11783791205695707976443166667720921392696500389077735261392171272162409822326492577009954416508375580336668290146152645360831181 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (49885114183767531983367590626737188600734995831619197007172601524560165007274548757826379151132950130875193927286206293773761154565332157971808901623989 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanH0) + ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanP6) / (13 : Rat))) = N3.frac (49885114183767531983367590626737188600734995831619197007172601524560165007274548757826379151132950130875193927286206293773761154565332157971808901623989) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23810813045 : Int) * 274877906944 - (5952703261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G023082P02AtanUp - q11EdgeS000G023082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((49885114183767531983367590626737188600734995831619197007172601524560165007274548757826379151132950130875193927286206293773761154565332157971808901623989 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanH0) + ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P02AtanUp - q11EdgeS000G023082P02AtanDown)) = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P02AtanSeries.lo = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f4c587b2b2b3edf
  have hBridge52 : q11EdgeS000G023082P02AtanSeries.hi = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51c77e7c8c58e7cb
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanH0) - ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanP6) / (13 : Rat))) = q11EdgeS000G023082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanH0) + ((q11EdgeS000G023082P02AtanDown * q11EdgeS000G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P02AtanUp - q11EdgeS000G023082P02AtanDown)) = q11EdgeS000G023082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58f92d85a05fa419 : q11EdgeS000G023082P02AtanShifted.lo = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_073194c351807592 : q11EdgeS000G023082P02AtanShifted.hi = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanShifted_exact : atanS q11EdgeS000G023082P02AtanReduced = q11EdgeS000G023082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P02AtanReduced q11EdgeS000G023082P02AtanRatio q11EdgeS000G023082P02AtanIndex q11EdgeS000G023082P02AtanSeries q11EdgeS000G023082P02AtanShifted
    q11EdgeS000G023082P02AtanIndex_exact q11EdgeS000G023082P02AtanRatio_exact q11EdgeS000G023082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P02AtanSeries.lo = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f4c587b2b2b3edf
  have hBridge5 : q11EdgeS000G023082P02AtanSeries.hi = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51c77e7c8c58e7cb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P02AtanSeries.lo) = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P02AtanSeries.hi) = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P02AtanShifted.lo = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58f92d85a05fa419
  have hBridge17 : q11EdgeS000G023082P02AtanShifted.hi = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_073194c351807592
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P02AtanSeries.lo) = q11EdgeS000G023082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P02AtanSeries.hi) = q11EdgeS000G023082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bf6a0d20192ab982 : q11EdgeS000G023082P02AtanPositive.lo = N3.frac (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a571dee2fa25c0ed : q11EdgeS000G023082P02AtanPositive.hi = N3.frac (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P02AtanPositive_exact : atanP q11EdgeS000G023082P02AtanMagnitude = q11EdgeS000G023082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P02AtanMagnitude q11EdgeS000G023082P02AtanReduced q11EdgeS000G023082P02AtanShifted q11EdgeS000G023082P02AtanPositive
    q11EdgeS000G023082P02AtanReduced_exact q11EdgeS000G023082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P02AtanMagnitude = N3.frac (2382735901094454049981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (2382735901094454049981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2331135829169454049980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P02AtanShifted.lo = N3.frac (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58f92d85a05fa419
  have hBridge24 : q11EdgeS000G023082P02AtanShifted.hi = N3.frac (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_073194c351807592
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (49885114185862920804864909819364023220019166343616622613070857014184467472688430148742731756331559787156888635170017352062033793606360390314909521113269 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P02AtanShifted.hi) = N3.frac (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (49885114183767531983285928953681717344458244686611891021921214776863856301913101010910293651064227537316514943179803251002028043314619320139458341539659 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P02AtanShifted.lo) = N3.frac (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P02AtanPositive.lo = N3.frac (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf6a0d20192ab982
  have hBridge46 : q11EdgeS000G023082P02AtanPositive.hi = N3.frac (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a571dee2fa25c0ed
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P02AtanShifted.hi) = q11EdgeS000G023082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P02AtanShifted.lo) = q11EdgeS000G023082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P02AtanValue_exact : atanI q11EdgeS000G023082P02AtanArgument = q11EdgeS000G023082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P02AtanArgument q11EdgeS000G023082P02AtanMagnitude q11EdgeS000G023082P02AtanPositive q11EdgeS000G023082P02AtanValue
    q11EdgeS000G023082P02AtanMagnitude_exact q11EdgeS000G023082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P02AtanArgument = N3.frac (2382735901094454049981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (2382735901094454049981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382735901094454049981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P02AtanPositive.lo = N3.frac (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf6a0d20192ab982
  have hBridge10 : q11EdgeS000G023082P02AtanPositive.hi = N3.frac (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a571dee2fa25c0ed
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703301734304 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20788346679910345329119898127492178216858467680535231650800600396773853077365350101552515795015761805204185133862901473262253316298990981673302568091384978296052645888 rfl
  have hInt13 : (68074787401172441949909428373043145860199064461388528863084700232094039208768295346667326880870358255055167492427721570006108877601180639592076394091516800354376196063 : Int) * 1099511627776 < ((1703301734304 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23155141897897114065437616627518189358905783362072151314965251242702668789864756885422230583888924395075316151250773941839451078848990521958522737508615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P02AtanPositive.lo) = N3.frac (1703301734304) 1099511627776 := root129_rdn_cert (1703301734304 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703301734306 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20788346923204798020541889228049972807075020821277607213282436217258691823749719781818902468299640398342564633530151871322908273439824859998684146986226466087675887615 rfl
  have hInt17 : (68074787401212408320169638462448645595289087631953984669605749465771595837395176994731203442104460531205563488650061279485365990775172422699678940335857362474586103841 : Int) * 1099511627776 ≤ (1703301734306 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23155141654602661374015625526960394768689230221329775752483415422217830043480387205155843910605045801936936651583523543778796121708156643633141158613773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G023082P02AtanPositive.hi) = N3.frac (1703301734306) 1099511627776 := root129_rup_cert (1703301734306 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P02AtanValue.lo = N3.frac (53228179197) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G023082P02AtanValue.hi = N3.frac (851650867153) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703301734304 : Int) * 34359738368 = (53228179197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P02AtanPositive.lo) = q11EdgeS000G023082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703301734306 : Int) * 549755813888 = (851650867153 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P02AtanPositive.hi) = q11EdgeS000G023082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P02 : EV := ⟨⟨((-336736399687 : Rat) / 549755813888), ((-673472799371 : Rat) / 1099511627776)⟩, ⟨((177300470575 : Rat) / 274877906944), ((1418403764603 : Rat) / 2199023255552)⟩, ⟨((53228179197 : Rat) / 34359738368), ((851650867153 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G023082P02AtU_exact : edge q11EdgeS000G023082P02U q11EdgeS000G023082Y = q11EdgeS000G023082P02 := by
  refine q11Edge082_exact q11EdgeS000G023082P02U q11EdgeS000G023082Y q11EdgeS000G023082P02LogArgument q11EdgeS000G023082P02AtanArgument q11EdgeS000G023082P02LogValue q11EdgeS000G023082P02AtanValue q11EdgeS000G023082P02
    q11EdgeS000G023082P02LogArgument_exact q11EdgeS000G023082P02AtanArgument_exact q11EdgeS000G023082P02LogValue_exact q11EdgeS000G023082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P02U = N3.frac (2382735901094454049981) (1250406181029753845000) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (1250406181029753845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250406181029753844999 rfl
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (2382735901094454049981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382735901094454049981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P02LogValue.lo = N3.frac (177300470575) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G023082P02LogValue.hi = N3.frac (1418403764603) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (177300470575 : Int) * (274877906944 : Int) = (177300470575 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.lo) = N3.frac (177300470575) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418403764603 : Int) * (2199023255552 : Int) = (1418403764603 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.hi) = N3.frac (1418403764603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P02AtanValue.lo = N3.frac (53228179197) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G023082P02AtanValue.hi = N3.frac (851650867153) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((177300470575 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97577436369 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.lo) - (1 : Rat)) = N3.frac (-97577436369) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382735901094454049981 : Int) * (-97577436369 : Int) * (343709033871299095501136199680000 : Int) = (-232501260773175967520815373158989 : Int) * 1250406181029753845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.lo) - (1 : Rat))) = N3.frac (-232501260773175967520815373158989) (343709033871299095501136199680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134261341355976209180131328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (53228179197 : Int) * (134261341355976209180131328 : Int) = (8583055859381214825703125 : Int) * 250081236205950769 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.lo) = N3.frac (8583055859381214825703125) (134261341355976209180131328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134261341355976209180131328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-232501260773175967520815373158989 : Int) * 134261341355976209180131328 + (8583055859381214825703125 : Int) * 343709033871299095501136199680000) * (343709033871299095501136199680000 : Int) = (-210528637773160057567015373158989 : Int) * 343709033871299095501136199680000 * 134261341355976209180131328 := rfl
  have hBridge57 : ((q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.lo)) = N3.frac (-210528637773160057567015373158989) (343709033871299095501136199680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418403764603 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780619490949 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780619490949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382735901094454049981 : Int) * (-780619490949 : Int) * (2749672270970392764009089597440000 : Int) = (-1860010086178259532463239623121969 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1860010086178259532463239623121969) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (851650867153 : Int) * (2148181461695619346882101248 : Int) = (137328893750260687436015625 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.hi) = N3.frac (137328893750260687436015625) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1860010086178259532463239623121969 : Int) * 2148181461695619346882101248 + (137328893750260687436015625 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (-1684229102177925852545139623121969 : Int) * 2749672270970392764009089597440000 * 2148181461695619346882101248 := rfl
  have hBridge77 : ((q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.hi)) = N3.frac (-1684229102177925852545139623121969) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343709033871299095501136199680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-673472799374 : Int) * 343709033871299095501136199680000 ≤ (-210528637773160057567015373158989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5691542289426648081388363841536 rfl
  have hInt80 : (-210528637773160057567015373158989 : Int) * 1099511627776 < ((-673472799374 : Int)+1) * 343709033871299095501136199680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338017491581872447419747835838463 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.lo))) = N3.frac (-673472799374) 1099511627776 := root129_rdn_cert (-673472799374 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-673472799371 : Int)-1) * 2749672270970392764009089597440000 < (-1684229102177925852545139623121969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2632664800195121305050062631469055 rfl
  have hInt84 : (-1684229102177925852545139623121969 : Int) * 1099511627776 ≤ (-673472799371 : Int) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117007470775271458959026965970944 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.hi))) = N3.frac (-673472799371) 1099511627776 := root129_rup_cert (-673472799371 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P02.g.lo = N3.frac (-336736399687) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-673472799374 : Int) * 549755813888 = (-336736399687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.lo))) = q11EdgeS000G023082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P02.g.hi = N3.frac (-673472799371) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-673472799371 : Int) * 1099511627776 = (-673472799371 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P02AtanValue.hi))) = q11EdgeS000G023082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P02.l.lo = N3.frac (177300470575) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177300470575 : Int) * 274877906944 = (177300470575 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.lo) = q11EdgeS000G023082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P02.l.hi = N3.frac (1418403764603) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418403764603 : Int) * 2199023255552 = (1418403764603 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P02LogValue.hi) = q11EdgeS000G023082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P02.a.lo = N3.frac (53228179197) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53228179197 : Int) * 34359738368 = (53228179197 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G023082P02AtanValue.lo = q11EdgeS000G023082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P02.a.hi = N3.frac (851650867153) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851650867153 : Int) * 549755813888 = (851650867153 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G023082P02AtanValue.hi = q11EdgeS000G023082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P02_exact : edge (q11EdgeS000G023082X - pinnedEdge 2) q11EdgeS000G023082Y = q11EdgeS000G023082P02 := by
  rw [q11EdgeS000G023082P02U_exact]
  exact q11EdgeS000G023082P02AtU_exact

end Li2Lean.P0.Q11Data
end
