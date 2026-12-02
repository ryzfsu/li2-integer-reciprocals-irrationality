/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082P07U : Rat := ((31938931370037583723 : Rat) / 25075336127636775625)
def q11EdgeS001G031082P07LogArgument : Rat := ((1029972091733471221175616093556234540729 : Rat) / 628772481913966085798116491946594140625)
def q11EdgeS001G031082P07AtanArgument : Rat := ((31938931370037583723 : Rat) / 3142730448750000000)
theorem q11EdgeS001G031082P07U_exact : q11EdgeS001G031082X - pinnedEdge 7 = q11EdgeS001G031082P07U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (36 : Int) * 200602689021094205000) * (25075336127636775625 : Int) = (31938931370037583723 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 7) = N3.frac (31938931370037583723) (25075336127636775625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P07U = N3.frac (31938931370037583723) (25075336127636775625) := rfl
  have hInt9 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31938931370037583723 : Int) * 25075336127636775625 = (31938931370037583723 : Int) * 25075336127636775625 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 7) = q11EdgeS001G031082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P07LogArgument_exact : q11EdgeS001G031082P07U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P07LogArgument := by
  have hBridge1 : q11EdgeS001G031082P07U = N3.frac (31938931370037583723) (25075336127636775625) := rfl
  have hInt2 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31938931370037583723 : Int) * (31938931370037583723 : Int) * (628772481913966085798116491946594140625 : Int) = (1020095337059970844799053593556234540729 : Int) * 25075336127636775625 * 25075336127636775625 := rfl
  have hBridge6 : (q11EdgeS001G031082P07U * q11EdgeS001G031082P07U) = N3.frac (1020095337059970844799053593556234540729) (628772481913966085798116491946594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07U ^ 2) = (q11EdgeS001G031082P07U * q11EdgeS001G031082P07U) := pow_two q11EdgeS001G031082P07U
  have hBridge8 : (q11EdgeS001G031082P07U ^ 2) = N3.frac (1020095337059970844799053593556234540729) (628772481913966085798116491946594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1020095337059970844799053593556234540729 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 628772481913966085798116491946594140625) * (628772481913966085798116491946594140625 : Int) = (1029972091733471221175616093556234540729 : Int) * 628772481913966085798116491946594140625 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P07U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (1029972091733471221175616093556234540729) (628772481913966085798116491946594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P07LogArgument = N3.frac (1029972091733471221175616093556234540729) (628772481913966085798116491946594140625) := rfl
  have hInt23 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1029972091733471221175616093556234540729 : Int) * 628772481913966085798116491946594140625 = (1029972091733471221175616093556234540729 : Int) * 628772481913966085798116491946594140625 := rfl
  have hBridge26 : ((q11EdgeS001G031082P07U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P07AtanArgument_exact : q11EdgeS001G031082P07U / q11EdgeS001G031082Y = q11EdgeS001G031082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P07U = N3.frac (31938931370037583723) (25075336127636775625) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3142730448750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31938931370037583723 : Int) * 40120537804218841 * (3142730448750000000 : Int) = (31938931370037583723 : Int) * 25075336127636775625 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P07U / q11EdgeS001G031082Y) = N3.frac (31938931370037583723) (3142730448750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P07AtanArgument = N3.frac (31938931370037583723) (3142730448750000000) := rfl
  have hInt10 : (3142730448750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3142730448750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31938931370037583723 : Int) * 3142730448750000000 = (31938931370037583723 : Int) * 3142730448750000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P07U / q11EdgeS001G031082Y) = q11EdgeS001G031082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P07LogK : Int := 1
def q11EdgeS001G031082P07LogDown : Rat := ((450268707569 : Rat) / 549755813888)
def q11EdgeS001G031082P07LogUp : Rat := ((900537415139 : Rat) / 1099511627776)
def q11EdgeS001G031082P07LogY : Rat := ((-99487106319 : Rat) / 1000024521457)
theorem q11EdgeS001G031082P07LogK_exact : logRed q11EdgeS001G031082P07LogArgument = q11EdgeS001G031082P07LogK := by
  have hBridge1 : q11EdgeS001G031082P07LogArgument = N3.frac (1029972091733471221175616093556234540729) (628772481913966085798116491946594140625) := rfl
  have hInt2 : (628772481913966085798116491946594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-97395629923520246511051189893839169381 : Int) * 1029972091733471221175616093556234540729 + (159540666240150627310709937113834264478 : Int) * 628772481913966085798116491946594140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P07LogArgument.num = (1029972091733471221175616093556234540729 : Int) ∧ q11EdgeS001G031082P07LogArgument.den = (628772481913966085798116491946594140625 : Nat) := N3.canonical hInt2 (-97395629923520246511051189893839169381) (159540666240150627310709937113834264478) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1029972091733471221175616093556234540729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1029972091733471221175616093556234540729 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1029972091733471221175616093556234540729 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 628772481913966085798116491946594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (628772481913966085798116491946594140625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 628772481913966085798116491946594140625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257544963827932171596232983893188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1029972091733471221175616093556234540729 : Int) * 1 * (1257544963827932171596232983893188281250 : Int) = (1029972091733471221175616093556234540729 : Int) * 628772481913966085798116491946594140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P07LogArgument / pow2z (1 : Int)) = N3.frac (1029972091733471221175616093556234540729) (1257544963827932171596232983893188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1257544963827932171596232983893188281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257544963827932171596232983893188281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1029972091733471221175616093556234540729 : Int) * 3 ≤ (4 : Int) * 1257544963827932171596232983893188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1940263580111315022858083654904049502813 rfl
  have hBridge42 : (q11EdgeS001G031082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1257544963827932171596232983893188281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257544963827932171596232983893188281249 rfl
  have hInt45 : (2 : Int) * 1257544963827932171596232983893188281250 ≤ (1029972091733471221175616093556234540729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574826347544549320334382312882327059687 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1029972091733471221175616093556234540729 : Int) - (Nat.log2 628772481913966085798116491946594140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G031082P07LogDown_exact : rdn (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK) = q11EdgeS001G031082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogArgument = N3.frac (1029972091733471221175616093556234540729) (628772481913966085798116491946594140625) := rfl
  have hInt10 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257544963827932171596232983893188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029972091733471221175616093556234540729 : Int) * 1 * (1257544963827932171596232983893188281250 : Int) = (1029972091733471221175616093556234540729 : Int) * 628772481913966085798116491946594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK) = N3.frac (1029972091733471221175616093556234540729) (1257544963827932171596232983893188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257544963827932171596232983893188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900537415138 : Int) * 1257544963827932171596232983893188281250 ≤ (1029972091733471221175616093556234540729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304788324789456652489181787750608126204 rfl
  have hInt18 : (1029972091733471221175616093556234540729 : Int) * 1099511627776 < ((900537415138 : Int)+1) * 1257544963827932171596232983893188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952756639038475519107051196142580155045 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK)) = N3.frac (900537415138) 1099511627776 := root129_rdn_cert (900537415138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P07LogDown = N3.frac (450268707569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900537415138 : Int) * 549755813888 = (450268707569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK)) = q11EdgeS001G031082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P07LogUp_exact : rup (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK) = q11EdgeS001G031082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogArgument = N3.frac (1029972091733471221175616093556234540729) (628772481913966085798116491946594140625) := rfl
  have hInt10 : (628772481913966085798116491946594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257544963827932171596232983893188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029972091733471221175616093556234540729 : Int) * 1 * (1257544963827932171596232983893188281250 : Int) = (1029972091733471221175616093556234540729 : Int) * 628772481913966085798116491946594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK) = N3.frac (1029972091733471221175616093556234540729) (1257544963827932171596232983893188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257544963827932171596232983893188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900537415139 : Int)-1) * 1257544963827932171596232983893188281250 < (1029972091733471221175616093556234540729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304788324789456652489181787750608126203 rfl
  have hInt18 : (1029972091733471221175616093556234540729 : Int) * 1099511627776 ≤ (900537415139 : Int) * 1257544963827932171596232983893188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 952756639038475519107051196142580155046 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK)) = N3.frac (900537415139) 1099511627776 := root129_rup_cert (900537415139 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P07LogUp = N3.frac (900537415139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900537415139 : Int) * 1099511627776 = (900537415139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P07LogArgument / pow2z q11EdgeS001G031082P07LogK)) = q11EdgeS001G031082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P07LogY_exact : logCoordinate q11EdgeS001G031082P07LogDown = q11EdgeS001G031082P07LogY := by
  have hBridge1 : q11EdgeS001G031082P07LogDown = N3.frac (450268707569) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450268707569 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99487106319 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P07LogDown - (1 : Rat)) = N3.frac (-99487106319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450268707569 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000024521457 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P07LogDown + (1 : Rat)) = N3.frac (1000024521457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99487106319 : Int) * 549755813888 * (1000024521457 : Int) = (-99487106319 : Int) * 549755813888 * (1000024521457 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P07LogDown - (1 : Rat)) / (q11EdgeS001G031082P07LogDown + (1 : Rat))) = N3.frac (-99487106319) (1000024521457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P07LogDown = ((q11EdgeS001G031082P07LogDown - (1 : Rat)) / (q11EdgeS001G031082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P07LogDown = N3.frac (-99487106319) (1000024521457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt23 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99487106319 : Int) * 1000024521457 = (-99487106319 : Int) * 1000024521457 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P07LogDown = q11EdgeS001G031082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P07LogH0 : Rat := ((386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268 : Rat) / 385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865)
def q11EdgeS001G031082P07LogH1 : Rat := ((387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769 : Rat) / 1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155)
def q11EdgeS001G031082P07LogH2 : Rat := ((77559980473687867613366756915327112779703324013282977440108986344354455648 : Rat) / 385056648038301740430580322039094551140513457000771383833618707817311928865)
def q11EdgeS001G031082P07LogH3 : Rat := ((11086449073996483597062204747573962955571052377975 : Rat) / 77007552886561997697599669141491746677092461393677)
def q11EdgeS001G031082P07LogH4 : Rat := ((11089618637581872474999188 : Rat) / 99004855308014883486882051)
def q11EdgeS001G031082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P07LogP1 : Rat := ((9897684323728009729761 : Rat) / 1000049043515301853402849)
def q11EdgeS001G031082P07LogP2 : Rat := ((97964154972171189308023830640232684249117121 : Rat) / 1000098089435870099968826871967425281520681316801)
def q11EdgeS001G031082P07LogP3 : Rat := ((969618280955320139673847758641802493498039383186953479462048338081 : Rat) / 1000147137761822702417091745556089743222112875326678919048360280044966049)
def q11EdgeS001G031082P07LogP4 : Rat := ((9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641 : Rat) / 1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601)
def q11EdgeS001G031082P07LogP5 : Rat := ((94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801 : Rat) / 1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249)
def q11EdgeS001G031082P07LogP6 : Rat := ((940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561 : Rat) / 1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401)
theorem q11EdgeS001G031082P07LogH6_exact : hsum (q11EdgeS001G031082P07LogY ^ 2) 6 0 = q11EdgeS001G031082P07LogH6 := by
  have hBridge1 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt2 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge6 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge8 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P07LogH5_exact : hsum (q11EdgeS001G031082P07LogY ^ 2) 5 1 = q11EdgeS001G031082P07LogH5 := by
  have hBridge1 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt2 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge6 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge8 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9897684323728009729761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1000049043515301853402849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH6)) = q11EdgeS001G031082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 5 0 q11EdgeS001G031082P07LogH6 q11EdgeS001G031082P07LogH5 q11EdgeS001G031082P07LogH6_exact hBridge32
theorem q11EdgeS001G031082P07LogH4_exact : hsum (q11EdgeS001G031082P07LogY ^ 2) 4 2 = q11EdgeS001G031082P07LogH4 := by
  have hBridge1 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt2 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge6 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge8 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogH4 = N3.frac (11089618637581872474999188) (99004855308014883486882051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11000539478668320387431339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9897684323728009729761 : Int) * (1 : Int) * (11000539478668320387431339 : Int) = (9897684323728009729761 : Int) * 1000049043515301853402849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH5) = N3.frac (9897684323728009729761) (11000539478668320387431339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11000539478668320387431339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99004855308014883486882051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11000539478668320387431339 + (9897684323728009729761 : Int) * 9) * (99004855308014883486882051 : Int) = (11089618637581872474999188 : Int) * 9 * 11000539478668320387431339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH5)) = N3.frac (11089618637581872474999188) (99004855308014883486882051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99004855308014883486882051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99004855308014883486882051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11089618637581872474999188 : Int) * 99004855308014883486882051 = (11089618637581872474999188 : Int) * 99004855308014883486882051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH5)) = q11EdgeS001G031082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 4 1 q11EdgeS001G031082P07LogH5 q11EdgeS001G031082P07LogH4 q11EdgeS001G031082P07LogH5_exact hBridge32
theorem q11EdgeS001G031082P07LogH3_exact : hsum (q11EdgeS001G031082P07LogY ^ 2) 3 3 = q11EdgeS001G031082P07LogH3 := by
  have hBridge1 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt2 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge6 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge8 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogH3 = N3.frac (11086449073996483597062204747573962955571052377975) (77007552886561997697599669141491746677092461393677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P07LogH4 = N3.frac (11089618637581872474999188) (99004855308014883486882051) := rfl
  have hInt19 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99004855308014883486882051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11001078983794571099657095591641678096727494484811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9897684323728009729761 : Int) * (11089618637581872474999188 : Int) * (11001078983794571099657095591641678096727494484811 : Int) = (12195727171701785343587022276040694120508270452 : Int) * 1000049043515301853402849 * 99004855308014883486882051 := rfl
  have hBridge23 : ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH4) = N3.frac (12195727171701785343587022276040694120508270452) (11001078983794571099657095591641678096727494484811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11001078983794571099657095591641678096727494484811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77007552886561997697599669141491746677092461393677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11001078983794571099657095591641678096727494484811 + (12195727171701785343587022276040694120508270452 : Int) * 7) * (77007552886561997697599669141491746677092461393677 : Int) = (11086449073996483597062204747573962955571052377975 : Int) * 7 * 11001078983794571099657095591641678096727494484811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH4)) = N3.frac (11086449073996483597062204747573962955571052377975) (77007552886561997697599669141491746677092461393677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77007552886561997697599669141491746677092461393677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77007552886561997697599669141491746677092461393677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11086449073996483597062204747573962955571052377975 : Int) * 77007552886561997697599669141491746677092461393677 = (11086449073996483597062204747573962955571052377975 : Int) * 77007552886561997697599669141491746677092461393677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH4)) = q11EdgeS001G031082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 3 2 q11EdgeS001G031082P07LogH4 q11EdgeS001G031082P07LogH3 q11EdgeS001G031082P07LogH4_exact hBridge32
theorem q11EdgeS001G031082P07LogH2_exact : hsum (q11EdgeS001G031082P07LogY ^ 2) 2 4 = q11EdgeS001G031082P07LogH2 := by
  have hBridge1 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt2 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge6 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge8 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogH2 = N3.frac (77559980473687867613366756915327112779703324013282977440108986344354455648) (385056648038301740430580322039094551140513457000771383833618707817311928865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P07LogH3 = N3.frac (11086449073996483597062204747573962955571052377975) (77007552886561997697599669141491746677092461393677) := rfl
  have hInt19 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77007552886561997697599669141491746677092461393677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77011329607660348086116064407818910228102691400154276766723741563462385773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9897684323728009729761 : Int) * (11086449073996483597062204747573962955571052377975 : Int) * (77011329607660348086116064407818910228102691400154276766723741563462385773 : Int) = (109730173205503905450138501501640510320126522625740134677048956178413975 : Int) * 1000049043515301853402849 * 77007552886561997697599669141491746677092461393677 := rfl
  have hBridge23 : ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH3) = N3.frac (109730173205503905450138501501640510320126522625740134677048956178413975) (77011329607660348086116064407818910228102691400154276766723741563462385773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77011329607660348086116064407818910228102691400154276766723741563462385773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (385056648038301740430580322039094551140513457000771383833618707817311928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77011329607660348086116064407818910228102691400154276766723741563462385773 + (109730173205503905450138501501640510320126522625740134677048956178413975 : Int) * 5) * (385056648038301740430580322039094551140513457000771383833618707817311928865 : Int) = (77559980473687867613366756915327112779703324013282977440108986344354455648 : Int) * 5 * 77011329607660348086116064407818910228102691400154276766723741563462385773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH3)) = N3.frac (77559980473687867613366756915327112779703324013282977440108986344354455648) (385056648038301740430580322039094551140513457000771383833618707817311928865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (385056648038301740430580322039094551140513457000771383833618707817311928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (385056648038301740430580322039094551140513457000771383833618707817311928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77559980473687867613366756915327112779703324013282977440108986344354455648 : Int) * 385056648038301740430580322039094551140513457000771383833618707817311928865 = (77559980473687867613366756915327112779703324013282977440108986344354455648 : Int) * 385056648038301740430580322039094551140513457000771383833618707817311928865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH3)) = q11EdgeS001G031082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 2 3 q11EdgeS001G031082P07LogH3 q11EdgeS001G031082P07LogH2 q11EdgeS001G031082P07LogH3_exact hBridge32
theorem q11EdgeS001G031082P07LogH1_exact : hsum (q11EdgeS001G031082P07LogY ^ 2) 1 5 = q11EdgeS001G031082P07LogH1 := by
  have hBridge1 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt2 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge6 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge8 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogH1 = N3.frac (387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769) (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P07LogH2 = N3.frac (77559980473687867613366756915327112779703324013282977440108986344354455648) (385056648038301740430580322039094551140513457000771383833618707817311928865) := rfl
  have hInt19 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (385056648038301740430580322039094551140513457000771383833618707817311928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385075532569911887262061646412413190097386054000280121260934082137741128333643211443634980076336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9897684323728009729761 : Int) * (77559980473687867613366756915327112779703324013282977440108986344354455648 : Int) * (385075532569911887262061646412413190097386054000280121260934082137741128333643211443634980076336385 : Int) = (767664202883070941697037516442456479309830812010928556012392947932533377933349532848296740140128 : Int) * 1000049043515301853402849 * 385056648038301740430580322039094551140513457000771383833618707817311928865 := rfl
  have hBridge23 : ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH2) = N3.frac (767664202883070941697037516442456479309830812010928556012392947932533377933349532848296740140128) (385075532569911887262061646412413190097386054000280121260934082137741128333643211443634980076336385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385075532569911887262061646412413190097386054000280121260934082137741128333643211443634980076336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 385075532569911887262061646412413190097386054000280121260934082137741128333643211443634980076336385 + (767664202883070941697037516442456479309830812010928556012392947932533377933349532848296740140128 : Int) * 3) * (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 : Int) = (387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769 : Int) * 3 * 385075532569911887262061646412413190097386054000280121260934082137741128333643211443634980076336385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH2)) = N3.frac (387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769) (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769 : Int) * 1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 = (387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769 : Int) * 1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH2)) = q11EdgeS001G031082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 1 4 q11EdgeS001G031082P07LogH2 q11EdgeS001G031082P07LogH1 q11EdgeS001G031082P07LogH2_exact hBridge32
theorem q11EdgeS001G031082P07LogH0_exact : hsum (q11EdgeS001G031082P07LogY ^ 2) 0 6 = q11EdgeS001G031082P07LogH0 := by
  have hBridge1 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt2 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge6 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge8 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P07LogH0 = N3.frac (386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268) (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P07LogH1 = N3.frac (387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769) (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155) := rfl
  have hInt19 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9897684323728009729761 : Int) * (387378525178561100087152758961740559535315546436312906928971260981538728467443260042179870296756769 : Int) * (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) = (1278050118669573437153568265609030748835201054835456926510133043435038059099490794711011648804097015703842771091479167403 : Int) * 1000049043515301853402849 * 1155226597709735661786184939237239570292158162000840363782802246413223385000929634330904940229009155 := rfl
  have hBridge23 : ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH1) = N3.frac (1278050118669573437153568265609030748835201054835456926510133043435038059099490794711011648804097015703842771091479167403) (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 + (1278050118669573437153568265609030748835201054835456926510133043435038059099490794711011648804097015703842771091479167403 : Int) * 1) * (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) = (386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268 : Int) * 1 * 385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH1)) = N3.frac (386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268) (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268 : Int) * 385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 = (386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268 : Int) * 385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P07LogY ^ 2) * q11EdgeS001G031082P07LogH1)) = q11EdgeS001G031082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 0 5 q11EdgeS001G031082P07LogH1 q11EdgeS001G031082P07LogH0 q11EdgeS001G031082P07LogH1_exact hBridge32
theorem q11EdgeS001G031082P07LogP0_exact : (q11EdgeS001G031082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P07LogP0 := by
  have hBridge1 : q11EdgeS001G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P07LogP1_exact : (q11EdgeS001G031082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P07LogP1 := by
  have hBridge1 : q11EdgeS001G031082P07LogP1 = N3.frac (9897684323728009729761) (1000049043515301853402849) := rfl
  have hBridge2 : q11EdgeS001G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt4 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge8 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge10 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9897684323728009729761 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1 * 1000049043515301853402849 := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogP0 * (q11EdgeS001G031082P07LogY ^ 2)) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9897684323728009729761 : Int) * 1000049043515301853402849 = (9897684323728009729761 : Int) * 1000049043515301853402849 := rfl
  have hBridge19 : (q11EdgeS001G031082P07LogP0 * (q11EdgeS001G031082P07LogY ^ 2)) = q11EdgeS001G031082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 0 q11EdgeS001G031082P07LogP0 q11EdgeS001G031082P07LogP1 q11EdgeS001G031082P07LogP0_exact hBridge19
theorem q11EdgeS001G031082P07LogP2_exact : (q11EdgeS001G031082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P07LogP2 := by
  have hBridge1 : q11EdgeS001G031082P07LogP2 = N3.frac (97964154972171189308023830640232684249117121) (1000098089435870099968826871967425281520681316801) := rfl
  have hBridge2 : q11EdgeS001G031082P07LogP1 = N3.frac (9897684323728009729761) (1000049043515301853402849) := rfl
  have hBridge3 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt4 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge8 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge10 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge9.trans hBridge8
  have hInt11 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000098089435870099968826871967425281520681316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9897684323728009729761 : Int) * (9897684323728009729761 : Int) * (1000098089435870099968826871967425281520681316801 : Int) = (97964154972171189308023830640232684249117121 : Int) * 1000049043515301853402849 * 1000049043515301853402849 := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogP1 * (q11EdgeS001G031082P07LogY ^ 2)) = N3.frac (97964154972171189308023830640232684249117121) (1000098089435870099968826871967425281520681316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000098089435870099968826871967425281520681316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000098089435870099968826871967425281520681316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97964154972171189308023830640232684249117121 : Int) * 1000098089435870099968826871967425281520681316801 = (97964154972171189308023830640232684249117121 : Int) * 1000098089435870099968826871967425281520681316801 := rfl
  have hBridge19 : (q11EdgeS001G031082P07LogP1 * (q11EdgeS001G031082P07LogY ^ 2)) = q11EdgeS001G031082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 1 q11EdgeS001G031082P07LogP1 q11EdgeS001G031082P07LogP2 q11EdgeS001G031082P07LogP1_exact hBridge19
theorem q11EdgeS001G031082P07LogP3_exact : (q11EdgeS001G031082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P07LogP3 := by
  have hBridge1 : q11EdgeS001G031082P07LogP3 = N3.frac (969618280955320139673847758641802493498039383186953479462048338081) (1000147137761822702417091745556089743222112875326678919048360280044966049) := rfl
  have hBridge2 : q11EdgeS001G031082P07LogP2 = N3.frac (97964154972171189308023830640232684249117121) (1000098089435870099968826871967425281520681316801) := rfl
  have hBridge3 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt4 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge8 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge10 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge9.trans hBridge8
  have hInt11 : (1000098089435870099968826871967425281520681316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000147137761822702417091745556089743222112875326678919048360280044966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97964154972171189308023830640232684249117121 : Int) * (9897684323728009729761 : Int) * (1000147137761822702417091745556089743222112875326678919048360280044966049 : Int) = (969618280955320139673847758641802493498039383186953479462048338081 : Int) * 1000098089435870099968826871967425281520681316801 * 1000049043515301853402849 := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogP2 * (q11EdgeS001G031082P07LogY ^ 2)) = N3.frac (969618280955320139673847758641802493498039383186953479462048338081) (1000147137761822702417091745556089743222112875326678919048360280044966049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000147137761822702417091745556089743222112875326678919048360280044966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000147137761822702417091745556089743222112875326678919048360280044966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (969618280955320139673847758641802493498039383186953479462048338081 : Int) * 1000147137761822702417091745556089743222112875326678919048360280044966049 = (969618280955320139673847758641802493498039383186953479462048338081 : Int) * 1000147137761822702417091745556089743222112875326678919048360280044966049 := rfl
  have hBridge19 : (q11EdgeS001G031082P07LogP2 * (q11EdgeS001G031082P07LogY ^ 2)) = q11EdgeS001G031082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 2 q11EdgeS001G031082P07LogP2 q11EdgeS001G031082P07LogP3 q11EdgeS001G031082P07LogP2_exact hBridge19
theorem q11EdgeS001G031082P07LogP4_exact : (q11EdgeS001G031082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P07LogP4 := by
  have hBridge1 : q11EdgeS001G031082P07LogP4 = N3.frac (9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641) (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601) := rfl
  have hBridge2 : q11EdgeS001G031082P07LogP3 = N3.frac (969618280955320139673847758641802493498039383186953479462048338081) (1000147137761822702417091745556089743222112875326678919048360280044966049) := rfl
  have hBridge3 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt4 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge8 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge10 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge9.trans hBridge8
  have hInt11 : (1000147137761822702417091745556089743222112875326678919048360280044966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (969618280955320139673847758641802493498039383186953479462048338081 : Int) * (9897684323728009729761 : Int) * (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 : Int) = (9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641 : Int) * 1000147137761822702417091745556089743222112875326678919048360280044966049 * 1000049043515301853402849 := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogP3 * (q11EdgeS001G031082P07LogY ^ 2)) = N3.frac (9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641) (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641 : Int) * 1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 = (9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641 : Int) * 1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 := rfl
  have hBridge19 : (q11EdgeS001G031082P07LogP3 * (q11EdgeS001G031082P07LogY ^ 2)) = q11EdgeS001G031082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 3 q11EdgeS001G031082P07LogP3 q11EdgeS001G031082P07LogP4 q11EdgeS001G031082P07LogP3_exact hBridge19
theorem q11EdgeS001G031082P07LogP5_exact : (q11EdgeS001G031082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P07LogP5 := by
  have hBridge1 : q11EdgeS001G031082P07LogP5 = N3.frac (94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801) (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249) := rfl
  have hBridge2 : q11EdgeS001G031082P07LogP4 = N3.frac (9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641) (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601) := rfl
  have hBridge3 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt4 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge8 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge10 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge9.trans hBridge8
  have hInt11 : (1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9596975659411573152585621281596854993805728019895542842739087438816562078424867975328641 : Int) * (9897684323728009729761 : Int) * (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 : Int) = (94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801 : Int) * 1000196188493277629252108172499774519733470270130597717560867745812314619048423925827623324873601 * 1000049043515301853402849 := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogP4 * (q11EdgeS001G031082P07LogY ^ 2)) = N3.frac (94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801) (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801 : Int) * 1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 = (94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801 : Int) * 1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 := rfl
  have hBridge19 : (q11EdgeS001G031082P07LogP4 * (q11EdgeS001G031082P07LogY ^ 2)) = q11EdgeS001G031082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 4 q11EdgeS001G031082P07LogP4 q11EdgeS001G031082P07LogP5 q11EdgeS001G031082P07LogP4_exact hBridge19
theorem q11EdgeS001G031082P07LogP6_exact : (q11EdgeS001G031082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P07LogP6 := by
  have hBridge1 : q11EdgeS001G031082P07LogP6 = N3.frac (940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561) (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401) := rfl
  have hBridge2 : q11EdgeS001G031082P07LogP5 = N3.frac (94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801) (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249) := rfl
  have hBridge3 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hInt4 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge8 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge10 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge9.trans hBridge8
  have hInt11 : (1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94987835539357206653445504821166101045924833216709957876851539898891788923746707273120209421856150149573384801 : Int) * (9897684323728009729761 : Int) * (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 : Int) = (940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561 : Int) * 1000245241630352854763930858376265171287401535997259694283546404157699442020982641629604766681870164002962814884658289249 * 1000049043515301853402849 := rfl
  have hBridge15 : (q11EdgeS001G031082P07LogP5 * (q11EdgeS001G031082P07LogY ^ 2)) = N3.frac (940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561) (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561 : Int) * 1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 = (940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561 : Int) * 1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 := rfl
  have hBridge19 : (q11EdgeS001G031082P07LogP5 * (q11EdgeS001G031082P07LogY ^ 2)) = q11EdgeS001G031082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07LogY ^ 2) 5 q11EdgeS001G031082P07LogP5 q11EdgeS001G031082P07LogP6 q11EdgeS001G031082P07LogP5_exact hBridge19
def q11EdgeS001G031082P07LogPositive : QI := ⟨((271314119363 : Rat) / 549755813888), ((67828529841 : Rat) / 137438953472)⟩
theorem q11EdgeS001G031082P07LogPositive_exact : logPos q11EdgeS001G031082P07LogArgument q11EdgeS001G031082P07LogK = q11EdgeS001G031082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P07LogArgument q11EdgeS001G031082P07LogK q11EdgeS001G031082P07LogDown q11EdgeS001G031082P07LogUp q11EdgeS001G031082P07LogY q11EdgeS001G031082P07LogH0 q11EdgeS001G031082P07LogP6 q11EdgeS001G031082P07LogPositive
    q11EdgeS001G031082P07LogDown_exact q11EdgeS001G031082P07LogUp_exact q11EdgeS001G031082P07LogY_exact q11EdgeS001G031082P07LogH0_exact q11EdgeS001G031082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P07LogDown = N3.frac (450268707569) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082P07LogUp = N3.frac (900537415139) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P07LogY = N3.frac (-99487106319) (1000024521457) := rfl
  have hBridge7 : q11EdgeS001G031082P07LogH0 = N3.frac (386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268) (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865) := rfl
  have hBridge8 : q11EdgeS001G031082P07LogP6 = N3.frac (940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561) (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450268707569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450268707568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000024521457 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024521456 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99487106319 : Int) * 1 < (0 : Int) * 1000024521457 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99487106318 rfl
  have hBridge16 : q11EdgeS001G031082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082P07LogY) = N3.frac (99487106319) (1000024521457) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99487106319) (1000024521457))
  have hInt18 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99487106319 : Int) * (386372468146355422521266948740471121694484792413780439225675498644149323237177807822108846821324110156844526501684920528268 : Int) * (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 : Int) = (-38439078817210902772735451967923973622168395978798419197967296368203824068209005820305492682503556943532059173626340821234864160925492 : Int) * 1000024521457 * 385094418027685849084113380474862090945649591358944982299165365600714285178078317027397835172520013141140683730593441360865 := rfl
  have hBridge22 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0) = N3.frac (-38439078817210902772735451967923973622168395978798419197967296368203824068209005820305492682503556943532059173626340821234864160925492) (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38439078817210902772735451967923973622168395978798419197967296368203824068209005820305492682503556943532059173626340821234864160925492 : Int) * (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 : Int) = (-76878157634421805545470903935847947244336791957596838395934592736407648136418011640610985365007113887064118347252681642469728321850984 : Int) * 1 * 385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) = N3.frac (-76878157634421805545470903935847947244336791957596838395934592736407648136418011640610985365007113887064118347252681642469728321850984) (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1000318825846761836048915171926870782643187079493698708525559398821135360550830051206777557311782501070821144578665879635605045723575202713820032443043294257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99487106319 : Int) * (940159610762750142272468618698699330045681480620757568996119863839114647183301747517790669486700327777039817800310934321414074762561 : Int) * (1000318825846761836048915171926870782643187079493698708525559398821135360550830051206777557311782501070821144578665879635605045723575202713820032443043294257 : Int) = (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959 : Int) * 1000024521457 * 1000294297173166359028488408286591984534161780380570062933125696885483588131099488740301690019723655088061019859154027244069603442289385562670401 := rfl
  have hBridge32 : ((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) = N3.frac (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959) (1000318825846761836048915171926870782643187079493698708525559398821135360550830051206777557311782501070821144578665879635605045723575202713820032443043294257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000024521457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99487106319 : Int) * (-99487106319 : Int) * (1000049043515301853402849 : Int) = (9897684323728009729761 : Int) * 1000024521457 * 1000024521457 := rfl
  have hBridge37 : (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) = N3.frac (9897684323728009729761) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082P07LogY ^ 2) = (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogY) := pow_two q11EdgeS001G031082P07LogY
  have hBridge39 : (q11EdgeS001G031082P07LogY ^ 2) = N3.frac (9897684323728009729761) (1000049043515301853402849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1000049043515301853402849 - (9897684323728009729761 : Int) * 1) * (1000049043515301853402849 : Int) = (990151359191573843673088 : Int) * 1 * 1000049043515301853402849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2)) = N3.frac (990151359191573843673088) (1000049043515301853402849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1000318825846761836048915171926870782643187079493698708525559398821135360550830051206777557311782501070821144578665879635605045723575202713820032443043294257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1000049043515301853402849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (990418471433631486516022872219141245920551179155536585958603118118490517948000590272664864914566016964337621548169181510855670359651361601336306151964278784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (990151359191573843673088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959 : Int) * 1000049043515301853402849 * (990418471433631486516022872219141245920551179155536585958603118118490517948000590272664864914566016964337621548169181510855670359651361601336306151964278784 : Int) = (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959 : Int) * 1000318825846761836048915171926870782643187079493698708525559398821135360550830051206777557311782501070821144578665879635605045723575202713820032443043294257 * (990151359191573843673088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))) = N3.frac (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959) (990418471433631486516022872219141245920551179155536585958603118118490517948000590272664864914566016964337621548169181510855670359651361601336306151964278784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (990418471433631486516022872219141245920551179155536585958603118118490517948000590272664864914566016964337621548169181510855670359651361601336306151964278784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959 : Int) * (495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 : Int) = (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959 : Int) * 1 * 990418471433631486516022872219141245920551179155536585958603118118490517948000590272664864914566016964337621548169181510855670359651361601336306151964278784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2)))) = N3.frac (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959) (495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G031082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G031082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G031082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900537415139 : Int) * 549755813888 - (450268707569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G031082P07LogUp - q11EdgeS001G031082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900537415138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450268707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (900537415138 : Int) = (1 : Int) * 1099511627776 * (450268707569 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082P07LogUp - q11EdgeS001G031082P07LogDown) / q11EdgeS001G031082P07LogDown) = N3.frac (1) (900537415138) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76878157634421805545470903935847947244336791957596838395934592736407648136418011640610985365007113887064118347252681642469728321850984 : Int) * 495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 - (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959 : Int) * 385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305) * (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) = (-38060506136969420543580567383444586154770259458167809606188140296048064692504225444868497077585559366597019049053690934019015239544441733165542666996546898511 : Int) * 385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 * 495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) = N3.frac (-38060506136969420543580567383444586154770259458167809606188140296048064692504225444868497077585559366597019049053690934019015239544441733165542666996546898511) (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38060506136969420543580567383444586154770259458167809606188140296048064692504225444868497077585559366597019049053690934019015239544441733165542666996546898511 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920) * (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 : Int) = (8973298529616138110708535503138866889052240953521116328023793466261695072251715120565302311430175000004655645203484022165843306107489981827199473725084419954602695132478689 : Int) * 190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) + ((q11EdgeS001G031082P07LogK : Rat) * L2.lo)) = N3.frac (8973298529616138110708535503138866889052240953521116328023793466261695072251715120565302311430175000004655645203484022165843306107489981827199473725084419954602695132478689) (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76878157634421805545470903935847947244336791957596838395934592736407648136418011640610985365007113887064118347252681642469728321850984 : Int) * 495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 + (93533759152783380089093461735068571675268784589326646385040954992229802415155314836760934679209544666046509280595922634092748174325920887722959 : Int) * 385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305) * (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) = (-38060506136897399549032924180775984189234256657977852642054358778331583157160208497008827485161253446894027699660835121872956379116190317071311707913000220081 : Int) * 385103861103898455007471205050504529915993645194736558240114180345362752372591597012191454876357089178224563646800491707521812472580305 * 495209235716815743258011436109570622960275589577768292979301559059245258974000295136332432457283008482168810774084590755427835179825680800668153075982139392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) = N3.frac (-38060506136897399549032924180775984189234256657977852642054358778331583157160208497008827485161253446894027699660835121872956379116190317071311707913000220081) (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900537415138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38060506136897399549032924180775984189234256657977852642054358778331583157160208497008827485161253446894027699660835121872956379116190317071311707913000220081 : Int) * 900537415138 + (1 : Int) * 190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920) * (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) = (-38060506136685686462440339179513646107780992403988854711372090481502541273014393584151633588721986424559997181691141679798475917430363068203935412654285944241 : Int) * 190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 * 900537415138 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) + ((q11EdgeS001G031082P07LogUp - q11EdgeS001G031082P07LogDown) / q11EdgeS001G031082P07LogDown)) = N3.frac (-38060506136685686462440339179513646107780992403988854711372090481502541273014393584151633588721986424559997181691141679798475917430363068203935412654285944241) (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38060506136685686462440339179513646107780992403988854711372090481502541273014393584151633588721986424559997181691141679798475917430363068203935412654285944241 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920) * (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 : Int) = (8973298529643197101313974094111949823254778629100296052207424973804587930021382074696874359004081236239750655375241072917164556475808657097513401460078720928328704399737631 : Int) * 190655555750974061154334402902184689839706101987440792797031100237809424704990113627487986496053958265634992148022567440839716544232887108257238934253123665920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) + ((q11EdgeS001G031082P07LogUp - q11EdgeS001G031082P07LogDown) / q11EdgeS001G031082P07LogDown)) + ((q11EdgeS001G031082P07LogK : Rat) * L2.hi)) = N3.frac (8973298529643197101313974094111949823254778629100296052207424973804587930021382074696874359004081236239750655375241072917164556475808657097513401460078720928328704399737631) (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542628238726 : Int) * 18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 ≤ (8973298529616138110708535503138866889052240953521116328023793466261695072251715120565302311430175000004655645203484022165843306107489981827199473725084419954602695132478689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3500046161474190172150622865810123538824944082246774982853959396451942938902669553279607707554801221927570034156538328953967935903955797110735368426593348468315308020465664 rfl
  have hInt115 : (8973298529616138110708535503138866889052240953521116328023793466261695072251715120565302311430175000004655645203484022165843306107489981827199473725084419954602695132478689 : Int) * 1099511627776 < ((542628238726 : Int)+1) * 18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14682284518512197190742901580885651477931695587881169276506458945929479552646833165406304090546047764281821764627962502730117580475675923265969699613598651531684691979534335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) + ((q11EdgeS001G031082P07LogK : Rat) * L2.lo))) = N3.frac (542628238726) 1099511627776 := root129_rdn_cert (542628238726 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542628238728 : Int)-1) * 18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 < (8973298529643197101313974094111949823254778629100296052207424973804587930021382074696874359004081236239750655375241072917164556475808657097513401460078720928328704399737631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15069390288049079728479375205192852668099606524118222316940489240361482061953877336400653375100860687682050448962309272439588606287147571161646922091147605740655648132038655 rfl
  have hInt119 : (8973298529643197101313974094111949823254778629100296052207424973804587930021382074696874359004081236239750655375241072917164556475808657097513401460078720928328704399737631 : Int) * 1099511627776 ≤ (542628238728 : Int) * 18182330679986387362893524446695775016756639670127944259360418342381422491549502718685911798100848986209391798784500831684085516379631720376705068040192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3112940391937307634414149241502922348657033146009721942419929102019940429595625382285258422999988298527341349822191559244496910092484149215058145949044394259344351867961344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) + ((q11EdgeS001G031082P07LogUp - q11EdgeS001G031082P07LogDown) / q11EdgeS001G031082P07LogDown)) + ((q11EdgeS001G031082P07LogK : Rat) * L2.hi))) = N3.frac (542628238728) 1099511627776 := root129_rup_cert (542628238728 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082P07LogPositive.lo = N3.frac (271314119363) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G031082P07LogPositive.hi = N3.frac (67828529841) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542628238726 : Int) * 549755813888 = (271314119363 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) + ((q11EdgeS001G031082P07LogK : Rat) * L2.lo))) = q11EdgeS001G031082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542628238728 : Int) * 137438953472 = (67828529841 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082P07LogY * q11EdgeS001G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P07LogY) * q11EdgeS001G031082P07LogP6) / ((1 : Rat) - (q11EdgeS001G031082P07LogY ^ 2))))) + ((q11EdgeS001G031082P07LogUp - q11EdgeS001G031082P07LogDown) / q11EdgeS001G031082P07LogDown)) + ((q11EdgeS001G031082P07LogK : Rat) * L2.hi))) = q11EdgeS001G031082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082P07LogValue : QI := ⟨((271314119363 : Rat) / 549755813888), ((67828529841 : Rat) / 137438953472)⟩
theorem q11EdgeS001G031082P07LogValue_exact : logI q11EdgeS001G031082P07LogArgument = q11EdgeS001G031082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P07LogArgument q11EdgeS001G031082P07LogK q11EdgeS001G031082P07LogPositive q11EdgeS001G031082P07LogValue q11EdgeS001G031082P07LogK_exact q11EdgeS001G031082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P07LogArgument = N3.frac (1029972091733471221175616093556234540729) (628772481913966085798116491946594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (628772481913966085798116491946594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628772481913966085798116491946594140624 rfl
  have hInt7 : (0 : Int) * 628772481913966085798116491946594140625 < (1029972091733471221175616093556234540729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029972091733471221175616093556234540728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P07LogPositive.lo = N3.frac (271314119363) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G031082P07LogPositive.hi = N3.frac (67828529841) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G031082P07LogValue.lo = N3.frac (271314119363) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G031082P07LogValue.hi = N3.frac (67828529841) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271314119363 : Int) * 549755813888 = (271314119363 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G031082P07LogPositive.lo = q11EdgeS001G031082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67828529841 : Int) * 137438953472 = (67828529841 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G031082P07LogPositive.hi = q11EdgeS001G031082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P07AtanMagnitude : Rat := ((31938931370037583723 : Rat) / 3142730448750000000)
def q11EdgeS001G031082P07AtanReduced : Rat := ((3142730448750000000 : Rat) / 31938931370037583723)
def q11EdgeS001G031082P07AtanRatio : Rat := ((3142730448750000000 : Rat) / 31938931370037583723)
def q11EdgeS001G031082P07AtanDown : Rat := ((108189864943 : Rat) / 1099511627776)
def q11EdgeS001G031082P07AtanUp : Rat := ((6761866559 : Rat) / 68719476736)
def q11EdgeS001G031082P07AtanIndex : Nat := 0
theorem q11EdgeS001G031082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P07AtanArgument = q11EdgeS001G031082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P07AtanArgument = N3.frac (31938931370037583723) (3142730448750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3142730448750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142730448749999999 rfl
  have hInt5 : (0 : Int) * 3142730448750000000 ≤ (31938931370037583723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31938931370037583723 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P07AtanMagnitude = N3.frac (31938931370037583723) (3142730448750000000) := rfl
  have hInt8 : (3142730448750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3142730448750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31938931370037583723 : Int) * 3142730448750000000 = (31938931370037583723 : Int) * 3142730448750000000 := rfl
  have hBridge11 : q11EdgeS001G031082P07AtanArgument = q11EdgeS001G031082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P07AtanMagnitude = q11EdgeS001G031082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P07AtanMagnitude = N3.frac (31938931370037583723) (3142730448750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3142730448750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142730448749999999 rfl
  have hInt5 : (1 : Int) * 3142730448750000000 < (31938931370037583723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28796200921287583722 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3142730448750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3142730448750000000 * (31938931370037583723 : Int) = (3142730448750000000 : Int) * 1 * (31938931370037583723 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P07AtanMagnitude) = N3.frac (3142730448750000000) (31938931370037583723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P07AtanReduced = N3.frac (3142730448750000000) (31938931370037583723) := rfl
  have hInt14 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3142730448750000000 : Int) * 31938931370037583723 = (3142730448750000000 : Int) * 31938931370037583723 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P07AtanMagnitude) = q11EdgeS001G031082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P07AtanIndex_exact : atIdx q11EdgeS001G031082P07AtanReduced = q11EdgeS001G031082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P07AtanReduced = N3.frac (3142730448750000000) (31938931370037583723) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31938931370037583723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31938931370037583722 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3142730448750000000 : Int) * 8 < (1 : Int) * 31938931370037583723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6797087780037583722 rfl
  have hBridge13 : q11EdgeS001G031082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P07AtanIndex]
theorem q11EdgeS001G031082P07AtanRatio_exact : (q11EdgeS001G031082P07AtanReduced - (q11EdgeS001G031082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P07AtanReduced * ((q11EdgeS001G031082P07AtanIndex : Rat) / 4)) = q11EdgeS001G031082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P07AtanReduced = N3.frac (3142730448750000000) (31938931370037583723) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3142730448750000000 : Int) * 1 - (0 : Int) * 31938931370037583723) * (31938931370037583723 : Int) = (3142730448750000000 : Int) * 31938931370037583723 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P07AtanReduced - ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3142730448750000000) (31938931370037583723) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3142730448750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31938931370037583723 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P07AtanReduced * ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P07AtanReduced * ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3142730448750000000 : Int) * 1 * (31938931370037583723 : Int) = (3142730448750000000 : Int) * 31938931370037583723 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P07AtanReduced - ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P07AtanReduced * ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3142730448750000000) (31938931370037583723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P07AtanRatio = N3.frac (3142730448750000000) (31938931370037583723) := rfl
  have hInt35 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31938931370037583723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3142730448750000000 : Int) * 31938931370037583723 = (3142730448750000000 : Int) * 31938931370037583723 := rfl
  have hBridge38 : ((q11EdgeS001G031082P07AtanReduced - ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P07AtanReduced * ((q11EdgeS001G031082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P07AtanDown_exact : rdn q11EdgeS001G031082P07AtanRatio = q11EdgeS001G031082P07AtanDown := by
  have hBridge1 : q11EdgeS001G031082P07AtanRatio = N3.frac (3142730448750000000) (31938931370037583723) := rfl
  have hInt2 : 0 < (31938931370037583723 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108189864943 : Int) * 31938931370037583723 ≤ (3142730448750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18199304654574877211 rfl
  have hInt4 : (3142730448750000000 : Int) * 1099511627776 < ((108189864943 : Int)+1) * 31938931370037583723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13739626715462706511 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P07AtanRatio) = N3.frac (108189864943) 1099511627776 := root129_rdn_cert (108189864943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108189864943 : Int) * 1099511627776 = (108189864943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P07AtanRatio) = q11EdgeS001G031082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P07AtanUp_exact : rup q11EdgeS001G031082P07AtanRatio = q11EdgeS001G031082P07AtanUp := by
  have hBridge1 : q11EdgeS001G031082P07AtanRatio = N3.frac (3142730448750000000) (31938931370037583723) := rfl
  have hInt2 : 0 < (31938931370037583723 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108189864944 : Int)-1) * 31938931370037583723 < (3142730448750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18199304654574877210 rfl
  have hInt4 : (3142730448750000000 : Int) * 1099511627776 ≤ (108189864944 : Int) * 31938931370037583723 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13739626715462706512 rfl
  have hBridge5 : (rup q11EdgeS001G031082P07AtanRatio) = N3.frac (108189864944) 1099511627776 := root129_rup_cert (108189864944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P07AtanUp = N3.frac (6761866559) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108189864944 : Int) * 68719476736 = (6761866559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P07AtanRatio) = q11EdgeS001G031082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P07AtanH0 : Rat := ((8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G031082P07AtanH1 : Rat := ((2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G031082P07AtanH2 : Rat := ((1216020341441419736047887875341652677141380832934628891405664526241859042213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G031082P07AtanH3 : Rat := ((143607702536542337547522835539578648595194469194239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G031082P07AtanH4 : Rat := ((13192838593873459698228695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G031082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P07AtanP1 : Rat := ((11705046876384580393249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G031082P07AtanP2 : Rat := ((137008122378360422437288019959119555484776001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G031082P07AtanP3 : Rat := ((1603686494884143990234195412363507990394540755616964105297257617249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G031082P07AtanP4 : Rat := ((18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G031082P07AtanP5 : Rat := ((219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G031082P07AtanP6 : Rat := ((2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G031082P07AtanH6_exact : hsum (-q11EdgeS001G031082P07AtanDown ^ 2) 6 0 = q11EdgeS001G031082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge8 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (-11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P07AtanH5_exact : hsum (-q11EdgeS001G031082P07AtanDown ^ 2) 5 1 = q11EdgeS001G031082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge8 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (-11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11705046876384580393249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH6)) = q11EdgeS001G031082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P07AtanDown ^ 2) 5 0 q11EdgeS001G031082P07AtanH6 q11EdgeS001G031082P07AtanH5 q11EdgeS001G031082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cfc4693c5ea6fbcc : q11EdgeS001G031082P07AtanH4 = N3.frac (13192838593873459698228695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanH4_exact : hsum (-q11EdgeS001G031082P07AtanDown ^ 2) 4 2 = q11EdgeS001G031082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge8 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (-11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P07AtanH4 = N3.frac (13192838593873459698228695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfc4693c5ea6fbcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11705046876384580393249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11705046876384580393249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH5) = N3.frac (-11705046876384580393249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11705046876384580393249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13192838593873459698228695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH5)) = N3.frac (13192838593873459698228695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13192838593873459698228695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13192838593873459698228695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH5)) = q11EdgeS001G031082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P07AtanDown ^ 2) 4 1 q11EdgeS001G031082P07AtanH5 q11EdgeS001G031082P07AtanH4 q11EdgeS001G031082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87ca97c2f7c3f65c : q11EdgeS001G031082P07AtanH3 = N3.frac (143607702536542337547522835539578648595194469194239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanH3_exact : hsum (-q11EdgeS001G031082P07AtanDown ^ 2) 3 3 = q11EdgeS001G031082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge8 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (-11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P07AtanH3 = N3.frac (143607702536542337547522835539578648595194469194239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87ca97c2f7c3f65c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P07AtanH4 = N3.frac (13192838593873459698228695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfc4693c5ea6fbcc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11705046876384580393249 : Int) * (13192838593873459698228695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-154422794173864479234566128476195764391836080055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH4) = N3.frac (-154422794173864479234566128476195764391836080055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-154422794173864479234566128476195764391836080055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143607702536542337547522835539578648595194469194239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH4)) = N3.frac (143607702536542337547522835539578648595194469194239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143607702536542337547522835539578648595194469194239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143607702536542337547522835539578648595194469194239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH4)) = q11EdgeS001G031082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P07AtanDown ^ 2) 3 2 q11EdgeS001G031082P07AtanH4 q11EdgeS001G031082P07AtanH3 q11EdgeS001G031082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b73d06ab2a1cf4a : q11EdgeS001G031082P07AtanH2 = N3.frac (1216020341441419736047887875341652677141380832934628891405664526241859042213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanH2_exact : hsum (-q11EdgeS001G031082P07AtanDown ^ 2) 2 4 = q11EdgeS001G031082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge8 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (-11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P07AtanH2 = N3.frac (1216020341441419736047887875341652677141380832934628891405664526241859042213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b73d06ab2a1cf4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P07AtanH3 = N3.frac (143607702536542337547522835539578648595194469194239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87ca97c2f7c3f65c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11705046876384580393249 : Int) * (143607702536542337547522835539578648595194469194239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1680934890000120870667458534637970865413101520035009314521714250785292511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH3) = N3.frac (-1680934890000120870667458534637970865413101520035009314521714250785292511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1680934890000120870667458534637970865413101520035009314521714250785292511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216020341441419736047887875341652677141380832934628891405664526241859042213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH3)) = N3.frac (1216020341441419736047887875341652677141380832934628891405664526241859042213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216020341441419736047887875341652677141380832934628891405664526241859042213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216020341441419736047887875341652677141380832934628891405664526241859042213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH3)) = q11EdgeS001G031082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P07AtanDown ^ 2) 2 3 q11EdgeS001G031082P07AtanH3 q11EdgeS001G031082P07AtanH2 q11EdgeS001G031082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_194832dc5f8713e8 : q11EdgeS001G031082P07AtanH1 = N3.frac (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanH1_exact : hsum (-q11EdgeS001G031082P07AtanDown ^ 2) 1 5 = q11EdgeS001G031082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge8 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (-11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P07AtanH1 = N3.frac (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_194832dc5f8713e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P07AtanH2 = N3.frac (1216020341441419736047887875341652677141380832934628891405664526241859042213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b73d06ab2a1cf4a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11705046876384580393249 : Int) * (1216020341441419736047887875341652677141380832934628891405664526241859042213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14233575099209000999542399015252255601445508205672361691468087561357959582375891207127102031220037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH2) = N3.frac (-14233575099209000999542399015252255601445508205672361691468087561357959582375891207127102031220037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14233575099209000999542399015252255601445508205672361691468087561357959582375891207127102031220037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH2)) = N3.frac (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH2)) = q11EdgeS001G031082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P07AtanDown ^ 2) 1 4 q11EdgeS001G031082P07AtanH2 q11EdgeS001G031082P07AtanH1 q11EdgeS001G031082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_370f7de0e6e467c0 : q11EdgeS001G031082P07AtanH0 = N3.frac (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanH0_exact : hsum (-q11EdgeS001G031082P07AtanDown ^ 2) 0 6 = q11EdgeS001G031082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge8 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (-11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P07AtanH0 = N3.frac (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_370f7de0e6e467c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P07AtanH1 = N3.frac (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_194832dc5f8713e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11705046876384580393249 : Int) * (2452831451389442144166707671610580436764678215116261587597364969473305823694263944069394108380525243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-28710507118383846513110130342041024617660734466551959797947692479378301378061371791733282125068081742362436992486111284507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH1) = N3.frac (-28710507118383846513110130342041024617660734466551959797947692479378301378061371791733282125068081742362436992486111284507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-28710507118383846513110130342041024617660734466551959797947692479378301378061371791733282125068081742362436992486111284507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH1)) = N3.frac (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P07AtanDown ^ 2)) * q11EdgeS001G031082P07AtanH1)) = q11EdgeS001G031082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P07AtanDown ^ 2) 0 5 q11EdgeS001G031082P07AtanH1 q11EdgeS001G031082P07AtanH0 q11EdgeS001G031082P07AtanH1_exact hBridge33
theorem q11EdgeS001G031082P07AtanP0_exact : (q11EdgeS001G031082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9b99ac0283c23d97 : q11EdgeS001G031082P07AtanP1 = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanP1_exact : (q11EdgeS001G031082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P07AtanP1 = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b99ac0283c23d97
  have hBridge2 : q11EdgeS001G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge10 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11705046876384580393249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07AtanP0 * (q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11705046876384580393249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11705046876384580393249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P07AtanP0 * (q11EdgeS001G031082P07AtanDown ^ 2)) = q11EdgeS001G031082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07AtanDown ^ 2) 0 q11EdgeS001G031082P07AtanP0 q11EdgeS001G031082P07AtanP1 q11EdgeS001G031082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b45712bd00efecca : q11EdgeS001G031082P07AtanP2 = N3.frac (137008122378360422437288019959119555484776001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanP2_exact : (q11EdgeS001G031082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P07AtanP2 = N3.frac (137008122378360422437288019959119555484776001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b45712bd00efecca
  have hBridge2 : q11EdgeS001G031082P07AtanP1 = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b99ac0283c23d97
  have hBridge3 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge10 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11705046876384580393249 : Int) * (11705046876384580393249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (137008122378360422437288019959119555484776001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07AtanP1 * (q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (137008122378360422437288019959119555484776001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137008122378360422437288019959119555484776001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (137008122378360422437288019959119555484776001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P07AtanP1 * (q11EdgeS001G031082P07AtanDown ^ 2)) = q11EdgeS001G031082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07AtanDown ^ 2) 1 q11EdgeS001G031082P07AtanP1 q11EdgeS001G031082P07AtanP2 q11EdgeS001G031082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48c5266591bd87ff : q11EdgeS001G031082P07AtanP3 = N3.frac (1603686494884143990234195412363507990394540755616964105297257617249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanP3_exact : (q11EdgeS001G031082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P07AtanP3 = N3.frac (1603686494884143990234195412363507990394540755616964105297257617249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c5266591bd87ff
  have hBridge2 : q11EdgeS001G031082P07AtanP2 = N3.frac (137008122378360422437288019959119555484776001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b45712bd00efecca
  have hBridge3 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge10 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137008122378360422437288019959119555484776001 : Int) * (11705046876384580393249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1603686494884143990234195412363507990394540755616964105297257617249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07AtanP2 * (q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (1603686494884143990234195412363507990394540755616964105297257617249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1603686494884143990234195412363507990394540755616964105297257617249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1603686494884143990234195412363507990394540755616964105297257617249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P07AtanP2 * (q11EdgeS001G031082P07AtanDown ^ 2)) = q11EdgeS001G031082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07AtanDown ^ 2) 2 q11EdgeS001G031082P07AtanP2 q11EdgeS001G031082P07AtanP3 q11EdgeS001G031082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_552b986c9ebbabfb : q11EdgeS001G031082P07AtanP4 = N3.frac (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanP4_exact : (q11EdgeS001G031082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P07AtanP4 = N3.frac (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_552b986c9ebbabfb
  have hBridge2 : q11EdgeS001G031082P07AtanP3 = N3.frac (1603686494884143990234195412363507990394540755616964105297257617249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c5266591bd87ff
  have hBridge3 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge10 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1603686494884143990234195412363507990394540755616964105297257617249 : Int) * (11705046876384580393249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07AtanP3 * (q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P07AtanP3 * (q11EdgeS001G031082P07AtanDown ^ 2)) = q11EdgeS001G031082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07AtanDown ^ 2) 3 q11EdgeS001G031082P07AtanP3 q11EdgeS001G031082P07AtanP4 q11EdgeS001G031082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79d0f694e9b42501 : q11EdgeS001G031082P07AtanP5 = N3.frac (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanP5_exact : (q11EdgeS001G031082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P07AtanP5 = N3.frac (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79d0f694e9b42501
  have hBridge2 : q11EdgeS001G031082P07AtanP4 = N3.frac (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_552b986c9ebbabfb
  have hBridge3 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge10 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18771225597643785977675598042318017866662526898472111351771729985378347942606881145552001 : Int) * (11705046876384580393249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07AtanP4 * (q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P07AtanP4 * (q11EdgeS001G031082P07AtanDown ^ 2)) = q11EdgeS001G031082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07AtanDown ^ 2) 4 q11EdgeS001G031082P07AtanP4 q11EdgeS001G031082P07AtanP5 q11EdgeS001G031082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72878772ee3a0144 : q11EdgeS001G031082P07AtanP6 = N3.frac (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanP6_exact : (q11EdgeS001G031082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P07AtanP6 = N3.frac (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72878772ee3a0144
  have hBridge2 : q11EdgeS001G031082P07AtanP5 = N3.frac (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79d0f694e9b42501
  have hBridge3 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108189864943 : Int) * (108189864943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11705046876384580393249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P07AtanDown ^ 2) = (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanDown) := pow_two q11EdgeS001G031082P07AtanDown
  have hBridge10 : (q11EdgeS001G031082P07AtanDown ^ 2) = N3.frac (11705046876384580393249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219718075547610675340911906865781904258756312873906238792966270011392046154309551520664455033768668151758841249 : Int) * (11705046876384580393249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P07AtanP5 * (q11EdgeS001G031082P07AtanDown ^ 2)) = N3.frac (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P07AtanP5 * (q11EdgeS001G031082P07AtanDown ^ 2)) = q11EdgeS001G031082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P07AtanDown ^ 2) 5 q11EdgeS001G031082P07AtanP5 q11EdgeS001G031082P07AtanP6 q11EdgeS001G031082P07AtanP5_exact hBridge19
def q11EdgeS001G031082P07AtanSeries : QI := ⟨((15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Rat) / (45045 * 2 ^ 520)), ((15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G031082P07AtanShifted : QI := ⟨((15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Rat) / (45045 * 2 ^ 520)), ((15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G031082P07AtanPositive : QI := ⟨((4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G031082P07AtanValue : QI := ⟨((1619266118243 : Rat) / 1099511627776), ((1619266118245 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1ae7baa94112f23a : q11EdgeS001G031082P07AtanSeries.lo = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a957c9de68eae0bc : q11EdgeS001G031082P07AtanSeries.hi = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanSeries_exact : atser q11EdgeS001G031082P07AtanRatio = q11EdgeS001G031082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P07AtanRatio q11EdgeS001G031082P07AtanDown q11EdgeS001G031082P07AtanUp q11EdgeS001G031082P07AtanH0 q11EdgeS001G031082P07AtanP6 q11EdgeS001G031082P07AtanSeries
    q11EdgeS001G031082P07AtanDown_exact q11EdgeS001G031082P07AtanUp_exact q11EdgeS001G031082P07AtanH0_exact q11EdgeS001G031082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P07AtanDown = N3.frac (108189864943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082P07AtanUp = N3.frac (6761866559) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G031082P07AtanH0 = N3.frac (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_370f7de0e6e467c0
  have hBridge7 : q11EdgeS001G031082P07AtanP6 = N3.frac (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72878772ee3a0144
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108189864943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108189864943 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (108189864943 : Int) * (8918785320452754416644649800648395119934769837686707512160286977933965708910293367599987866990609504183042053893083953263333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (964922179275394475949131413155681741855443035709114917286964978310797371219397891143151339378152690106815513361582080265320521384035019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanH0) = N3.frac (964922179275394475949131413155681741855443035709114917286964978310797371219397891143151339378152690106815513361582080265320521384035019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108189864943 : Int) * (2571810373873791588561404754995481798021995543451695372957227992235970421465922698783849654297150385723088550639285785302552982328001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (278243817008411847693787804105319180303214502389386810444620510995668692484940964858302764448025939821141305690493945421862901551168293917168943 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanP6) = N3.frac (278243817008411847693787804105319180303214502389386810444620510995668692484940964858302764448025939821141305690493945421862901551168293917168943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (278243817008411847693787804105319180303214502389386810444620510995668692484940964858302764448025939821141305690493945421862901551168293917168943 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (278243817008411847693787804105319180303214502389386810444620510995668692484940964858302764448025939821141305690493945421862901551168293917168943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanP6) / (13 : Rat)) = N3.frac (278243817008411847693787804105319180303214502389386810444620510995668692484940964858302764448025939821141305690493945421862901551168293917168943) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((964922179275394475949131413155681741855443035709114917286964978310797371219397891143151339378152690106815513361582080265320521384035019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (278243817008411847693787804105319180303214502389386810444620510995668692484940964858302764448025939821141305690493945421862901551168293917168943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanH0) - ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanP6) / (13 : Rat))) = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((964922179275394475949131413155681741855443035709114917286964978310797371219397891143151339378152690106815513361582080265320521384035019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (278243817008411847693787804105319180303214502389386810444620510995668692484940964858302764448025939821141305690493945421862901551168293917168943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15164751373783889523977734226828298177459801555003640173472094264756375979558279200110074409401601642320087378962881511267324314246962010474700036449599044892967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanH0) + ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanP6) / (13 : Rat))) = N3.frac (15164751373783889523977734226828298177459801555003640173472094264756375979558279200110074409401601642320087378962881511267324314246962010474700036449599044892967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6761866559 : Int) * 1099511627776 - (108189864943 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G031082P07AtanUp - q11EdgeS001G031082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15164751373783889523977734226828298177459801555003640173472094264756375979558279200110074409401601642320087378962881511267324314246962010474700036449599044892967 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanH0) + ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P07AtanUp - q11EdgeS001G031082P07AtanDown)) = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P07AtanSeries.lo = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae7baa94112f23a
  have hBridge52 : q11EdgeS001G031082P07AtanSeries.hi = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a957c9de68eae0bc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanH0) - ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanP6) / (13 : Rat))) = q11EdgeS001G031082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanH0) + ((q11EdgeS001G031082P07AtanDown * q11EdgeS001G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P07AtanUp - q11EdgeS001G031082P07AtanDown)) = q11EdgeS001G031082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b868fc8babb5c15f : q11EdgeS001G031082P07AtanShifted.lo = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfccca3e88558065 : q11EdgeS001G031082P07AtanShifted.hi = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanShifted_exact : atanS q11EdgeS001G031082P07AtanReduced = q11EdgeS001G031082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P07AtanReduced q11EdgeS001G031082P07AtanRatio q11EdgeS001G031082P07AtanIndex q11EdgeS001G031082P07AtanSeries q11EdgeS001G031082P07AtanShifted
    q11EdgeS001G031082P07AtanIndex_exact q11EdgeS001G031082P07AtanRatio_exact q11EdgeS001G031082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P07AtanSeries.lo = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae7baa94112f23a
  have hBridge5 : q11EdgeS001G031082P07AtanSeries.hi = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a957c9de68eae0bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P07AtanSeries.lo) = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P07AtanSeries.hi) = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P07AtanShifted.lo = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b868fc8babb5c15f
  have hBridge17 : q11EdgeS001G031082P07AtanShifted.hi = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfccca3e88558065
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P07AtanSeries.lo) = q11EdgeS001G031082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P07AtanSeries.hi) = q11EdgeS001G031082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_59320580d8feecf1 : q11EdgeS001G031082P07AtanPositive.lo = N3.frac (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7bddcc3f2629e6e : q11EdgeS001G031082P07AtanPositive.hi = N3.frac (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P07AtanPositive_exact : atanP q11EdgeS001G031082P07AtanMagnitude = q11EdgeS001G031082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P07AtanMagnitude q11EdgeS001G031082P07AtanReduced q11EdgeS001G031082P07AtanShifted q11EdgeS001G031082P07AtanPositive
    q11EdgeS001G031082P07AtanReduced_exact q11EdgeS001G031082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P07AtanMagnitude = N3.frac (31938931370037583723) (3142730448750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3142730448750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142730448749999999 rfl
  have hInt7 : (1 : Int) * 3142730448750000000 < (31938931370037583723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28796200921287583722 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P07AtanShifted.lo = N3.frac (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b868fc8babb5c15f
  have hBridge24 : q11EdgeS001G031082P07AtanShifted.hi = N3.frac (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfccca3e88558065
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15164751373924508687426718096890882224675834731246085776808437890246826704804604070085210751759920830732582374803775915379688075575287464539173577261220885870887 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P07AtanShifted.hi) = N3.frac (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15164751373781961294325865932723780227977351693084138896970535814159994759417079216071153768515133604162462559199921002018889191205188500566950440172753064117977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P07AtanShifted.lo) = N3.frac (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P07AtanPositive.lo = N3.frac (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59320580d8feecf1
  have hBridge46 : q11EdgeS001G031082P07AtanPositive.hi = N3.frac (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7bddcc3f2629e6e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P07AtanShifted.hi) = q11EdgeS001G031082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P07AtanShifted.lo) = q11EdgeS001G031082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P07AtanValue_exact : atanI q11EdgeS001G031082P07AtanArgument = q11EdgeS001G031082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P07AtanArgument q11EdgeS001G031082P07AtanMagnitude q11EdgeS001G031082P07AtanPositive q11EdgeS001G031082P07AtanValue
    q11EdgeS001G031082P07AtanMagnitude_exact q11EdgeS001G031082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P07AtanArgument = N3.frac (31938931370037583723) (3142730448750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3142730448750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142730448749999999 rfl
  have hInt7 : (0 : Int) * 3142730448750000000 ≤ (31938931370037583723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31938931370037583723 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P07AtanPositive.lo = N3.frac (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59320580d8feecf1
  have hBridge10 : q11EdgeS001G031082P07AtanPositive.hi = N3.frac (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7bddcc3f2629e6e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619266118243 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1748449352412976916564828167775273337392570284207486227515821565064209823996769347006262307346818235286229374737403375743674000978072919024569231847801370560112748749737951232 rfl
  have hInt13 : (4343029917692135459919102428864192930203562444529891060768679705037762362401183569541397192962525367050025062945775454480425205664134081882416131416344843880292919767962405557 : Int) * 1099511627776 < ((1619266118243 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1200548246240657294130054430096710738839402535072710841329675628453597113184201959488075718829588819891004438993115492228529825444115231577174438657467467839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P07AtanPositive.lo) = N3.frac (1619266118243) 1099511627776 := root129_rdn_cert (1619266118243 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619266118245 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1788887275334011633759470920801516831931833921008289840879629029921670894732692251477418188411905311885532046476600520875643897144635039893949512949430740665878453218101428223 rfl
  have hInt17 : (4343029917694854335687266380559989139218967762635560087592060296598588090356104507466956980044914354948656570116220762487344678649147511564154575495974473250109766477422343499 : Int) * 1099511627776 ≤ (1619266118245 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1160110323319622576935411677070467244300138898271907227965868163596136042448279055016919837764501743291701767253918347096559929277553110707794157555838097734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G031082P07AtanPositive.hi) = N3.frac (1619266118245) 1099511627776 := root129_rup_cert (1619266118245 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P07AtanValue.lo = N3.frac (1619266118243) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082P07AtanValue.hi = N3.frac (1619266118245) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619266118243 : Int) * 1099511627776 = (1619266118243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P07AtanPositive.lo) = q11EdgeS001G031082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619266118245 : Int) * 1099511627776 = (1619266118245 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P07AtanPositive.hi) = q11EdgeS001G031082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P07 : EV := ⟨⟨((-425972883053 : Rat) / 549755813888), ((-851945766103 : Rat) / 1099511627776)⟩, ⟨((271314119363 : Rat) / 1099511627776), ((67828529841 : Rat) / 274877906944)⟩, ⟨((1619266118243 : Rat) / 1099511627776), ((1619266118245 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082P07AtU_exact : edge q11EdgeS001G031082P07U q11EdgeS001G031082Y = q11EdgeS001G031082P07 := by
  refine q11Edge082_exact q11EdgeS001G031082P07U q11EdgeS001G031082Y q11EdgeS001G031082P07LogArgument q11EdgeS001G031082P07AtanArgument q11EdgeS001G031082P07LogValue q11EdgeS001G031082P07AtanValue q11EdgeS001G031082P07
    q11EdgeS001G031082P07LogArgument_exact q11EdgeS001G031082P07AtanArgument_exact q11EdgeS001G031082P07LogValue_exact q11EdgeS001G031082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P07U = N3.frac (31938931370037583723) (25075336127636775625) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (25075336127636775625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25075336127636775624 rfl
  have hInt18 : (0 : Int) * 25075336127636775625 ≤ (31938931370037583723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31938931370037583723 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P07LogValue.lo = N3.frac (271314119363) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G031082P07LogValue.hi = N3.frac (67828529841) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271314119363 : Int) * (1099511627776 : Int) = (271314119363 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.lo) = N3.frac (271314119363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (67828529841 : Int) * (274877906944 : Int) = (67828529841 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.hi) = N3.frac (67828529841) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P07AtanValue.lo = N3.frac (1619266118243) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082P07AtanValue.hi = N3.frac (1619266118245) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271314119363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828197508413 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.lo) - (1 : Rat)) = N3.frac (-828197508413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27570623642728251667523829760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31938931370037583723 : Int) * (-828197508413 : Int) * (27570623642728251667523829760000 : Int) = (-26451743382038931361555484361599 : Int) * 25075336127636775625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.lo) - (1 : Rat))) = N3.frac (-26451743382038931361555484361599) (27570623642728251667523829760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1619266118243 : Int) * (344632795534103145844047872 : Int) = (63611461680393674394328125 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.lo) = N3.frac (63611461680393674394328125) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27570623642728251667523829760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27570623642728251667523829760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-26451743382038931361555484361599 : Int) * 344632795534103145844047872 + (63611461680393674394328125 : Int) * 27570623642728251667523829760000) * (27570623642728251667523829760000 : Int) = (-21362826447607437410009234361599 : Int) * 27570623642728251667523829760000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.lo)) = N3.frac (-21362826447607437410009234361599) (27570623642728251667523829760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((67828529841 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-207049377103 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.hi) - (1 : Rat)) = N3.frac (-207049377103) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25075336127636775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6892655910682062916880957440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31938931370037583723 : Int) * (-207049377103 : Int) * (6892655910682062916880957440000 : Int) = (-6612935845501748107546361694469 : Int) * 25075336127636775625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.hi) - (1 : Rat))) = N3.frac (-6612935845501748107546361694469) (6892655910682062916880957440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1619266118245 : Int) * (344632795534103145844047872 : Int) = (63611461680472242655546875 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.hi) = N3.frac (63611461680472242655546875) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6892655910682062916880957440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6892655910682062916880957440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6612935845501748107546361694469 : Int) * 344632795534103145844047872 + (63611461680472242655546875 : Int) * 6892655910682062916880957440000) * (6892655910682062916880957440000 : Int) = (-5340706611892303254435424194469 : Int) * 6892655910682062916880957440000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.hi)) = N3.frac (-5340706611892303254435424194469) (6892655910682062916880957440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27570623642728251667523829760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-851945766106 : Int) * 27570623642728251667523829760000 ≤ (-21362826447607437410009234361599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19279715535270356781133438386176 rfl
  have hInt80 : (-21362826447607437410009234361599 : Int) * 1099511627776 < ((-851945766106 : Int)+1) * 27570623642728251667523829760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8290908107457894886390391373823 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.lo))) = N3.frac (-851945766106) 1099511627776 := root129_rdn_cert (-851945766106 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6892655910682062916880957440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-851945766103 : Int)-1) * 6892655910682062916880957440000 < (-5340706611892303254435424194469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541658003160612452154847789055 rfl
  have hInt84 : (-5340706611892303254435424194469 : Int) * 1099511627776 ≤ (-851945766103 : Int) * 6892655910682062916880957440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5350997907521450464726109650944 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.hi))) = N3.frac (-851945766103) 1099511627776 := root129_rup_cert (-851945766103 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P07.g.lo = N3.frac (-425972883053) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-851945766106 : Int) * 549755813888 = (-425972883053 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.lo))) = q11EdgeS001G031082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P07.g.hi = N3.frac (-851945766103) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-851945766103 : Int) * 1099511627776 = (-851945766103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P07AtanValue.hi))) = q11EdgeS001G031082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P07.l.lo = N3.frac (271314119363) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271314119363 : Int) * 1099511627776 = (271314119363 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.lo) = q11EdgeS001G031082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P07.l.hi = N3.frac (67828529841) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (67828529841 : Int) * 274877906944 = (67828529841 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P07LogValue.hi) = q11EdgeS001G031082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P07.a.lo = N3.frac (1619266118243) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1619266118243 : Int) * 1099511627776 = (1619266118243 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082P07AtanValue.lo = q11EdgeS001G031082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P07.a.hi = N3.frac (1619266118245) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1619266118245 : Int) * 1099511627776 = (1619266118245 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082P07AtanValue.hi = q11EdgeS001G031082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P07_exact : edge (q11EdgeS001G031082X - pinnedEdge 7) q11EdgeS001G031082Y = q11EdgeS001G031082P07 := by
  rw [q11EdgeS001G031082P07U_exact]
  exact q11EdgeS001G031082P07AtU_exact

end Li2Lean.P0.Q11Data
end
