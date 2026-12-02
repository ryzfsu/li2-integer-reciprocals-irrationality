/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G026.Coordinates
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
def q11EdgeS004G026082P03U : Rat := ((2029976655770578929039 : Rat) / 1503835583371286211250)
def q11EdgeS004G026082P03LogArgument : Rat := ((5784729201420206024682091304968892197463521 : Rat) / 2261521461813656721047863268164379626562500)
def q11EdgeS004G026082P03AtanArgument : Rat := ((2029976655770578929039 : Rat) / 1289931772787500000000)
theorem q11EdgeS004G026082P03U_exact : q11EdgeS004G026082X - pinnedEdge 3 = q11EdgeS004G026082P03U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (20 : Int) * 6015342333485144845000) * (1503835583371286211250 : Int) = (2029976655770578929039 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 3) = N3.frac (2029976655770578929039) (1503835583371286211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P03U = N3.frac (2029976655770578929039) (1503835583371286211250) := rfl
  have hInt9 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2029976655770578929039 : Int) * 1503835583371286211250 = (2029976655770578929039 : Int) * 1503835583371286211250 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 3) = q11EdgeS004G026082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P03LogArgument_exact : q11EdgeS004G026082P03U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P03LogArgument := by
  have hBridge1 : q11EdgeS004G026082P03U = N3.frac (2029976655770578929039) (1503835583371286211250) := rfl
  have hInt2 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2029976655770578929039 : Int) * (2029976655770578929039 : Int) * (2261521461813656721047863268164379626562500 : Int) = (4120805222973503499161935054968892197463521 : Int) * 1503835583371286211250 * 1503835583371286211250 := rfl
  have hBridge6 : (q11EdgeS004G026082P03U * q11EdgeS004G026082P03U) = N3.frac (4120805222973503499161935054968892197463521) (2261521461813656721047863268164379626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03U ^ 2) = (q11EdgeS004G026082P03U * q11EdgeS004G026082P03U) := pow_two q11EdgeS004G026082P03U
  have hBridge8 : (q11EdgeS004G026082P03U ^ 2) = N3.frac (4120805222973503499161935054968892197463521) (2261521461813656721047863268164379626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4120805222973503499161935054968892197463521 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 2261521461813656721047863268164379626562500) * (2261521461813656721047863268164379626562500 : Int) = (5784729201420206024682091304968892197463521 : Int) * 2261521461813656721047863268164379626562500 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P03U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (5784729201420206024682091304968892197463521) (2261521461813656721047863268164379626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P03LogArgument = N3.frac (5784729201420206024682091304968892197463521) (2261521461813656721047863268164379626562500) := rfl
  have hInt23 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5784729201420206024682091304968892197463521 : Int) * 2261521461813656721047863268164379626562500 = (5784729201420206024682091304968892197463521 : Int) * 2261521461813656721047863268164379626562500 := rfl
  have hBridge26 : ((q11EdgeS004G026082P03U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P03AtanArgument_exact : q11EdgeS004G026082P03U / q11EdgeS004G026082Y = q11EdgeS004G026082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P03U = N3.frac (2029976655770578929039) (1503835583371286211250) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1289931772787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2029976655770578929039 : Int) * 1203068466697028969 * (1289931772787500000000 : Int) = (2029976655770578929039 : Int) * 1503835583371286211250 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P03U / q11EdgeS004G026082Y) = N3.frac (2029976655770578929039) (1289931772787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P03AtanArgument = N3.frac (2029976655770578929039) (1289931772787500000000) := rfl
  have hInt10 : (1289931772787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1289931772787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2029976655770578929039 : Int) * 1289931772787500000000 = (2029976655770578929039 : Int) * 1289931772787500000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P03U / q11EdgeS004G026082Y) = q11EdgeS004G026082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P03LogK : Int := 1
def q11EdgeS004G026082P03LogDown : Rat := ((703108187109 : Rat) / 549755813888)
def q11EdgeS004G026082P03LogUp : Rat := ((1406216374219 : Rat) / 1099511627776)
def q11EdgeS004G026082P03LogY : Rat := ((153352373221 : Rat) / 1252864000997)
theorem q11EdgeS004G026082P03LogK_exact : logRed q11EdgeS004G026082P03LogArgument = q11EdgeS004G026082P03LogK := by
  have hBridge1 : q11EdgeS004G026082P03LogArgument = N3.frac (5784729201420206024682091304968892197463521) (2261521461813656721047863268164379626562500) := rfl
  have hInt2 : (2261521461813656721047863268164379626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (353609792906510567198824116031288128516381 : Int) * 5784729201420206024682091304968892197463521 + (-904495902194091155907690926709246482963663 : Int) * 2261521461813656721047863268164379626562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P03LogArgument.num = (5784729201420206024682091304968892197463521 : Int) ∧ q11EdgeS004G026082P03LogArgument.den = (2261521461813656721047863268164379626562500 : Nat) := N3.canonical hInt2 (353609792906510567198824116031288128516381) (-904495902194091155907690926709246482963663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5784729201420206024682091304968892197463521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5784729201420206024682091304968892197463521 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5784729201420206024682091304968892197463521 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2261521461813656721047863268164379626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2261521461813656721047863268164379626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2261521461813656721047863268164379626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5784729201420206024682091304968892197463521 : Int) * 1 * (9046085847254626884191453072657518506250000 : Int) = (5784729201420206024682091304968892197463521 : Int) * 2261521461813656721047863268164379626562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P03LogArgument / pow2z (2 : Int)) = N3.frac (5784729201420206024682091304968892197463521) (9046085847254626884191453072657518506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9046085847254626884191453072657518506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9046085847254626884191453072657518506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5784729201420206024682091304968892197463521 : Int) * 3 ≤ (4 : Int) * 9046085847254626884191453072657518506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18830155784757889462719538375723397432609437 rfl
  have hBridge42 : (q11EdgeS004G026082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (9046085847254626884191453072657518506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9046085847254626884191453072657518506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5784729201420206024682091304968892197463521 : Int) * 3 < (2 : Int) * 9046085847254626884191453072657518506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737984090248635694336632230408360420109436 rfl
  have hBridge46 : (q11EdgeS004G026082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5784729201420206024682091304968892197463521 : Int) - (Nat.log2 2261521461813656721047863268164379626562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G026082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G026082P03LogDown_exact : rdn (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK) = q11EdgeS004G026082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogArgument = N3.frac (5784729201420206024682091304968892197463521) (2261521461813656721047863268164379626562500) := rfl
  have hInt10 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523042923627313442095726536328759253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5784729201420206024682091304968892197463521 : Int) * 1 * (4523042923627313442095726536328759253125000 : Int) = (5784729201420206024682091304968892197463521 : Int) * 2261521461813656721047863268164379626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK) = N3.frac (5784729201420206024682091304968892197463521) (4523042923627313442095726536328759253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4523042923627313442095726536328759253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1406216374218 : Int) * 4523042923627313442095726536328759253125000 ≤ (5784729201420206024682091304968892197463521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1308303919422382453527203308526407159109296 rfl
  have hInt18 : (5784729201420206024682091304968892197463521 : Int) * 1099511627776 < ((1406216374218 : Int)+1) * 4523042923627313442095726536328759253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3214739004204930988568523227802352094015703 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK)) = N3.frac (1406216374218) 1099511627776 := root129_rdn_cert (1406216374218 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P03LogDown = N3.frac (703108187109) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1406216374218 : Int) * 549755813888 = (703108187109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK)) = q11EdgeS004G026082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P03LogUp_exact : rup (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK) = q11EdgeS004G026082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogArgument = N3.frac (5784729201420206024682091304968892197463521) (2261521461813656721047863268164379626562500) := rfl
  have hInt10 : (2261521461813656721047863268164379626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523042923627313442095726536328759253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5784729201420206024682091304968892197463521 : Int) * 1 * (4523042923627313442095726536328759253125000 : Int) = (5784729201420206024682091304968892197463521 : Int) * 2261521461813656721047863268164379626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK) = N3.frac (5784729201420206024682091304968892197463521) (4523042923627313442095726536328759253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4523042923627313442095726536328759253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1406216374219 : Int)-1) * 4523042923627313442095726536328759253125000 < (5784729201420206024682091304968892197463521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308303919422382453527203308526407159109295 rfl
  have hInt18 : (5784729201420206024682091304968892197463521 : Int) * 1099511627776 ≤ (1406216374219 : Int) * 4523042923627313442095726536328759253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3214739004204930988568523227802352094015704 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK)) = N3.frac (1406216374219) 1099511627776 := root129_rup_cert (1406216374219 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P03LogUp = N3.frac (1406216374219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1406216374219 : Int) * 1099511627776 = (1406216374219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P03LogArgument / pow2z q11EdgeS004G026082P03LogK)) = q11EdgeS004G026082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P03LogY_exact : logCoordinate q11EdgeS004G026082P03LogDown = q11EdgeS004G026082P03LogY := by
  have hBridge1 : q11EdgeS004G026082P03LogDown = N3.frac (703108187109) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((703108187109 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (153352373221 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P03LogDown - (1 : Rat)) = N3.frac (153352373221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((703108187109 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1252864000997 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P03LogDown + (1 : Rat)) = N3.frac (1252864000997) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153352373221 : Int) * 549755813888 * (1252864000997 : Int) = (153352373221 : Int) * 549755813888 * (1252864000997 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P03LogDown - (1 : Rat)) / (q11EdgeS004G026082P03LogDown + (1 : Rat))) = N3.frac (153352373221) (1252864000997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P03LogDown = ((q11EdgeS004G026082P03LogDown - (1 : Rat)) / (q11EdgeS004G026082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P03LogDown = N3.frac (153352373221) (1252864000997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt23 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153352373221 : Int) * 1252864000997 = (153352373221 : Int) * 1252864000997 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P03LogDown = q11EdgeS004G026082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P03LogH0 : Rat := ((4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996 : Rat) / 4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255)
def q11EdgeS004G026082P03LogH1 : Rat := ((1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901 : Rat) / 3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695)
def q11EdgeS004G026082P03LogH2 : Rat := ((387022247926432845264248031833053618724556303152488188744986359573740673696 : Rat) / 1914382797004405993477668820383538001144663458917593553811575016223263650855)
def q11EdgeS004G026082P03LogH3 : Rat := ((35257024910825319503425121546788771410527526034505 : Rat) / 243921969103205035368512099300549118644083447316019)
def q11EdgeS004G026082P03LogH4 : Rat := ((17478002808288934888167668 : Rat) / 155397152294426870882406891)
def q11EdgeS004G026082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P03LogP1 : Rat := ((23516950372512877914841 : Rat) / 1569668204994210816994009)
def q11EdgeS004G026082P03LogP2 : Rat := ((553046954823233587324684322297235652048055281 : Rat) / 2463858273769747832005172720207566854990741892081)
def q11EdgeS004G026082P03LogP3 : Rat := ((13005977790247355874677034228038704244871545626630326135648378325321 : Rat) / 3867439993948294936318522869461692931605380725086047583457727305501542729)
def q11EdgeS004G026082P03LogP4 : Rat := ((305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961 : Rat) / 6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561)
def q11EdgeS004G026082P03LogP5 : Rat := ((7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201 : Rat) / 9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049)
def q11EdgeS004G026082P03LogP6 : Rat := ((169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041 : Rat) / 14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441)
theorem q11EdgeS004G026082P03LogH6_exact : hsum (q11EdgeS004G026082P03LogY ^ 2) 6 0 = q11EdgeS004G026082P03LogH6 := by
  have hBridge1 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt2 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge6 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge8 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P03LogH5_exact : hsum (q11EdgeS004G026082P03LogY ^ 2) 5 1 = q11EdgeS004G026082P03LogH5 := by
  have hBridge1 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt2 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge6 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge8 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516950372512877914841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1569668204994210816994009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH6)) = q11EdgeS004G026082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 5 0 q11EdgeS004G026082P03LogH6 q11EdgeS004G026082P03LogH5 q11EdgeS004G026082P03LogH6_exact hBridge32
theorem q11EdgeS004G026082P03LogH4_exact : hsum (q11EdgeS004G026082P03LogY ^ 2) 4 2 = q11EdgeS004G026082P03LogH4 := by
  have hBridge1 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt2 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge6 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge8 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogH4 = N3.frac (17478002808288934888167668) (155397152294426870882406891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17266350254936318986934099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516950372512877914841 : Int) * (1 : Int) * (17266350254936318986934099 : Int) = (23516950372512877914841 : Int) * 1569668204994210816994009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH5) = N3.frac (23516950372512877914841) (17266350254936318986934099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17266350254936318986934099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155397152294426870882406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17266350254936318986934099 + (23516950372512877914841 : Int) * 9) * (155397152294426870882406891 : Int) = (17478002808288934888167668 : Int) * 9 * 17266350254936318986934099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH5)) = N3.frac (17478002808288934888167668) (155397152294426870882406891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155397152294426870882406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155397152294426870882406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17478002808288934888167668 : Int) * 155397152294426870882406891 = (17478002808288934888167668 : Int) * 155397152294426870882406891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH5)) = q11EdgeS004G026082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 4 1 q11EdgeS004G026082P03LogH5 q11EdgeS004G026082P03LogH4 q11EdgeS004G026082P03LogH5_exact hBridge32
theorem q11EdgeS004G026082P03LogH3_exact : hsum (q11EdgeS004G026082P03LogY ^ 2) 3 3 = q11EdgeS004G026082P03LogH3 := by
  have hBridge1 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt2 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge6 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge8 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogH3 = N3.frac (35257024910825319503425121546788771410527526034505) (243921969103205035368512099300549118644083447316019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P03LogH4 = N3.frac (17478002808288934888167668) (155397152294426870882406891) := rfl
  have hInt19 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155397152294426870882406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243921969103205035368512099300549118644083447316019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516950372512877914841 : Int) * (17478002808288934888167668 : Int) * (243921969103205035368512099300549118644083447316019 : Int) = (411029324653171593637678789567468747087033560788 : Int) * 1569668204994210816994009 * 155397152294426870882406891 := rfl
  have hBridge23 : ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH4) = N3.frac (411029324653171593637678789567468747087033560788) (243921969103205035368512099300549118644083447316019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243921969103205035368512099300549118644083447316019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243921969103205035368512099300549118644083447316019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243921969103205035368512099300549118644083447316019 + (411029324653171593637678789567468747087033560788 : Int) * 7) * (243921969103205035368512099300549118644083447316019 : Int) = (35257024910825319503425121546788771410527526034505 : Int) * 7 * 243921969103205035368512099300549118644083447316019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH4)) = N3.frac (35257024910825319503425121546788771410527526034505) (243921969103205035368512099300549118644083447316019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243921969103205035368512099300549118644083447316019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243921969103205035368512099300549118644083447316019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35257024910825319503425121546788771410527526034505 : Int) * 243921969103205035368512099300549118644083447316019 = (35257024910825319503425121546788771410527526034505 : Int) * 243921969103205035368512099300549118644083447316019 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH4)) = q11EdgeS004G026082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 3 2 q11EdgeS004G026082P03LogH4 q11EdgeS004G026082P03LogH3 q11EdgeS004G026082P03LogH4_exact hBridge32
theorem q11EdgeS004G026082P03LogH2_exact : hsum (q11EdgeS004G026082P03LogY ^ 2) 2 4 = q11EdgeS004G026082P03LogH2 := by
  have hBridge1 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt2 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge6 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge8 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogH2 = N3.frac (387022247926432845264248031833053618724556303152488188744986359573740673696) (1914382797004405993477668820383538001144663458917593553811575016223263650855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P03LogH3 = N3.frac (35257024910825319503425121546788771410527526034505) (243921969103205035368512099300549118644083447316019) := rfl
  have hInt19 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243921969103205035368512099300549118644083447316019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382876559400881198695533764076707600228932691783518710762315003244652730171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516950372512877914841 : Int) * (35257024910825319503425121546788771410527526034505 : Int) * (382876559400881198695533764076707600228932691783518710762315003244652730171 : Int) = (829137705110329313742853551269203699124722273793895596534271265817588705 : Int) * 1569668204994210816994009 * 243921969103205035368512099300549118644083447316019 := rfl
  have hBridge23 : ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH3) = N3.frac (829137705110329313742853551269203699124722273793895596534271265817588705) (382876559400881198695533764076707600228932691783518710762315003244652730171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382876559400881198695533764076707600228932691783518710762315003244652730171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1914382797004405993477668820383538001144663458917593553811575016223263650855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 382876559400881198695533764076707600228932691783518710762315003244652730171 + (829137705110329313742853551269203699124722273793895596534271265817588705 : Int) * 5) * (1914382797004405993477668820383538001144663458917593553811575016223263650855 : Int) = (387022247926432845264248031833053618724556303152488188744986359573740673696 : Int) * 5 * 382876559400881198695533764076707600228932691783518710762315003244652730171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH3)) = N3.frac (387022247926432845264248031833053618724556303152488188744986359573740673696) (1914382797004405993477668820383538001144663458917593553811575016223263650855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1914382797004405993477668820383538001144663458917593553811575016223263650855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1914382797004405993477668820383538001144663458917593553811575016223263650855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387022247926432845264248031833053618724556303152488188744986359573740673696 : Int) * 1914382797004405993477668820383538001144663458917593553811575016223263650855 = (387022247926432845264248031833053618724556303152488188744986359573740673696 : Int) * 1914382797004405993477668820383538001144663458917593553811575016223263650855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH3)) = q11EdgeS004G026082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 2 3 q11EdgeS004G026082P03LogH3 q11EdgeS004G026082P03LogH2 q11EdgeS004G026082P03LogH3_exact hBridge32
theorem q11EdgeS004G026082P03LogH1_exact : hsum (q11EdgeS004G026082P03LogY ^ 2) 1 5 = q11EdgeS004G026082P03LogH1 := by
  have hBridge1 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt2 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge6 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge8 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogH1 = N3.frac (1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901) (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P03LogH2 = N3.frac (387022247926432845264248031833053618724556303152488188744986359573740673696) (1914382797004405993477668820383538001144663458917593553811575016223263650855) := rfl
  have hInt19 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1914382797004405993477668820383538001144663458917593553811575016223263650855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516950372512877914841 : Int) * (387022247926432845264248031833053618724556303152488188744986359573740673696 : Int) * (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) = (9101582997544296292583661604162940472972775249950051753715764799017015946497845389215675056722336 : Int) * 1569668204994210816994009 * 1914382797004405993477668820383538001144663458917593553811575016223263650855 := rfl
  have hBridge23 : ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH2) = N3.frac (9101582997544296292583661604162940472972775249950051753715764799017015946497845389215675056722336) (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 + (9101582997544296292583661604162940472972775249950051753715764799017015946497845389215675056722336 : Int) * 3) * (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) = (1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901 : Int) * 3 * 3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH2)) = N3.frac (1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901) (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901 : Int) * 3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 = (1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901 : Int) * 3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH2)) = q11EdgeS004G026082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 1 4 q11EdgeS004G026082P03LogH2 q11EdgeS004G026082P03LogH1 q11EdgeS004G026082P03LogH2_exact hBridge32
theorem q11EdgeS004G026082P03LogH0_exact : hsum (q11EdgeS004G026082P03LogY ^ 2) 0 6 = q11EdgeS004G026082P03LogH0 := by
  have hBridge1 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt2 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge6 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge8 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P03LogH0 = N3.frac (4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996) (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P03LogH1 = N3.frac (1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901) (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695) := rfl
  have hInt19 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516950372512877914841 : Int) * (1010750185879445169798568561416330633234477005686374009796729516183352107883592837796135250390964901 : Int) * (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) = (23769761960335078680807053095955560563884314282960351087127918642142065114221439113235397709048438955079828680450897995741 : Int) * 1569668204994210816994009 * 3004945808645702620517954699436503078284512691309271874129041254153005275811284977220758726002727695 := rfl
  have hBridge23 : ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH1) = N3.frac (23769761960335078680807053095955560563884314282960351087127918642142065114221439113235397709048438955079828680450897995741) (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 + (23769761960335078680807053095955560563884314282960351087127918642142065114221439113235397709048438955079828680450897995741 : Int) * 1) * (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) = (4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996 : Int) * 1 * 4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH1)) = N3.frac (4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996) (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996 : Int) * 4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 = (4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996 : Int) * 4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P03LogY ^ 2) * q11EdgeS004G026082P03LogH1)) = q11EdgeS004G026082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 0 5 q11EdgeS004G026082P03LogH1 q11EdgeS004G026082P03LogH0 q11EdgeS004G026082P03LogH1_exact hBridge32
theorem q11EdgeS004G026082P03LogP0_exact : (q11EdgeS004G026082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P03LogP0 := by
  have hBridge1 : q11EdgeS004G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P03LogP1_exact : (q11EdgeS004G026082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P03LogP1 := by
  have hBridge1 : q11EdgeS004G026082P03LogP1 = N3.frac (23516950372512877914841) (1569668204994210816994009) := rfl
  have hBridge2 : q11EdgeS004G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt4 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge8 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge10 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23516950372512877914841 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1 * 1569668204994210816994009 := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogP0 * (q11EdgeS004G026082P03LogY ^ 2)) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23516950372512877914841 : Int) * 1569668204994210816994009 = (23516950372512877914841 : Int) * 1569668204994210816994009 := rfl
  have hBridge19 : (q11EdgeS004G026082P03LogP0 * (q11EdgeS004G026082P03LogY ^ 2)) = q11EdgeS004G026082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 0 q11EdgeS004G026082P03LogP0 q11EdgeS004G026082P03LogP1 q11EdgeS004G026082P03LogP0_exact hBridge19
theorem q11EdgeS004G026082P03LogP2_exact : (q11EdgeS004G026082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P03LogP2 := by
  have hBridge1 : q11EdgeS004G026082P03LogP2 = N3.frac (553046954823233587324684322297235652048055281) (2463858273769747832005172720207566854990741892081) := rfl
  have hBridge2 : q11EdgeS004G026082P03LogP1 = N3.frac (23516950372512877914841) (1569668204994210816994009) := rfl
  have hBridge3 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt4 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge8 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge10 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge9.trans hBridge8
  have hInt11 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2463858273769747832005172720207566854990741892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23516950372512877914841 : Int) * (23516950372512877914841 : Int) * (2463858273769747832005172720207566854990741892081 : Int) = (553046954823233587324684322297235652048055281 : Int) * 1569668204994210816994009 * 1569668204994210816994009 := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogP1 * (q11EdgeS004G026082P03LogY ^ 2)) = N3.frac (553046954823233587324684322297235652048055281) (2463858273769747832005172720207566854990741892081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2463858273769747832005172720207566854990741892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2463858273769747832005172720207566854990741892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553046954823233587324684322297235652048055281 : Int) * 2463858273769747832005172720207566854990741892081 = (553046954823233587324684322297235652048055281 : Int) * 2463858273769747832005172720207566854990741892081 := rfl
  have hBridge19 : (q11EdgeS004G026082P03LogP1 * (q11EdgeS004G026082P03LogY ^ 2)) = q11EdgeS004G026082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 1 q11EdgeS004G026082P03LogP1 q11EdgeS004G026082P03LogP2 q11EdgeS004G026082P03LogP1_exact hBridge19
theorem q11EdgeS004G026082P03LogP3_exact : (q11EdgeS004G026082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P03LogP3 := by
  have hBridge1 : q11EdgeS004G026082P03LogP3 = N3.frac (13005977790247355874677034228038704244871545626630326135648378325321) (3867439993948294936318522869461692931605380725086047583457727305501542729) := rfl
  have hBridge2 : q11EdgeS004G026082P03LogP2 = N3.frac (553046954823233587324684322297235652048055281) (2463858273769747832005172720207566854990741892081) := rfl
  have hBridge3 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt4 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge8 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge10 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge9.trans hBridge8
  have hInt11 : (2463858273769747832005172720207566854990741892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3867439993948294936318522869461692931605380725086047583457727305501542729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553046954823233587324684322297235652048055281 : Int) * (23516950372512877914841 : Int) * (3867439993948294936318522869461692931605380725086047583457727305501542729 : Int) = (13005977790247355874677034228038704244871545626630326135648378325321 : Int) * 2463858273769747832005172720207566854990741892081 * 1569668204994210816994009 := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogP2 * (q11EdgeS004G026082P03LogY ^ 2)) = N3.frac (13005977790247355874677034228038704244871545626630326135648378325321) (3867439993948294936318522869461692931605380725086047583457727305501542729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3867439993948294936318522869461692931605380725086047583457727305501542729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3867439993948294936318522869461692931605380725086047583457727305501542729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13005977790247355874677034228038704244871545626630326135648378325321 : Int) * 3867439993948294936318522869461692931605380725086047583457727305501542729 = (13005977790247355874677034228038704244871545626630326135648378325321 : Int) * 3867439993948294936318522869461692931605380725086047583457727305501542729 := rfl
  have hBridge19 : (q11EdgeS004G026082P03LogP2 * (q11EdgeS004G026082P03LogY ^ 2)) = q11EdgeS004G026082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 2 q11EdgeS004G026082P03LogP2 q11EdgeS004G026082P03LogP3 q11EdgeS004G026082P03LogP2_exact hBridge19
theorem q11EdgeS004G026082P03LogP4_exact : (q11EdgeS004G026082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P03LogP4 := by
  have hBridge1 : q11EdgeS004G026082P03LogP4 = N3.frac (305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961) (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561) := rfl
  have hBridge2 : q11EdgeS004G026082P03LogP3 = N3.frac (13005977790247355874677034228038704244871545626630326135648378325321) (3867439993948294936318522869461692931605380725086047583457727305501542729) := rfl
  have hBridge3 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt4 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge8 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge10 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge9.trans hBridge8
  have hInt11 : (3867439993948294936318522869461692931605380725086047583457727305501542729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13005977790247355874677034228038704244871545626630326135648378325321 : Int) * (23516950372512877914841 : Int) * (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 : Int) = (305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961 : Int) * 3867439993948294936318522869461692931605380725086047583457727305501542729 * 1569668204994210816994009 := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogP3 * (q11EdgeS004G026082P03LogY ^ 2)) = N3.frac (305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961) (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961 : Int) * 6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 = (305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961 : Int) * 6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 := rfl
  have hBridge19 : (q11EdgeS004G026082P03LogP3 * (q11EdgeS004G026082P03LogY ^ 2)) = q11EdgeS004G026082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 3 q11EdgeS004G026082P03LogP3 q11EdgeS004G026082P03LogP4 q11EdgeS004G026082P03LogP3_exact hBridge19
theorem q11EdgeS004G026082P03LogP5_exact : (q11EdgeS004G026082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P03LogP5 := by
  have hBridge1 : q11EdgeS004G026082P03LogP5 = N3.frac (7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201) (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049) := rfl
  have hBridge2 : q11EdgeS004G026082P03LogP4 = N3.frac (305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961) (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561) := rfl
  have hBridge3 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt4 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge8 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge10 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge9.trans hBridge8
  have hInt11 : (6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305860934239251772478532886215549567651016350746552235111096407508441553562465734031988961 : Int) * (23516950372512877914841 : Int) * (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 : Int) = (7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201 : Int) * 6070597593223641657612029695831319350069722608705599745715234856874758132952090863072239850510561 * 1569668204994210816994009 := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogP4 * (q11EdgeS004G026082P03LogY ^ 2)) = N3.frac (7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201) (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201 : Int) * 9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 = (7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201 : Int) * 9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 := rfl
  have hBridge19 : (q11EdgeS004G026082P03LogP4 * (q11EdgeS004G026082P03LogY ^ 2)) = q11EdgeS004G026082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 4 q11EdgeS004G026082P03LogP4 q11EdgeS004G026082P03LogP5 q11EdgeS004G026082P03LogP4_exact hBridge19
theorem q11EdgeS004G026082P03LogP6_exact : (q11EdgeS004G026082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P03LogP6 := by
  have hBridge1 : q11EdgeS004G026082P03LogP6 = N3.frac (169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041) (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441) := rfl
  have hBridge2 : q11EdgeS004G026082P03LogP5 = N3.frac (7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201) (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049) := rfl
  have hBridge3 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hInt4 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge8 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge10 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge9.trans hBridge8
  have hInt11 : (9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7192916411394908825974640992185805374272084709794946395558618925897175299655341989277471897201682481909610070201 : Int) * (23516950372512877914841 : Int) * (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 : Int) = (169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041 : Int) * 9528824027397529963844199067398900806924352597298116005137987320742579299809053061095568851266911503337840929993928229049 * 1569668204994210816994009 := rfl
  have hBridge15 : (q11EdgeS004G026082P03LogP5 * (q11EdgeS004G026082P03LogY ^ 2)) = N3.frac (169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041) (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041 : Int) * 14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 = (169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041 : Int) * 14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 := rfl
  have hBridge19 : (q11EdgeS004G026082P03LogP5 * (q11EdgeS004G026082P03LogY ^ 2)) = q11EdgeS004G026082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03LogY ^ 2) 5 q11EdgeS004G026082P03LogP5 q11EdgeS004G026082P03LogP6 q11EdgeS004G026082P03LogP5_exact hBridge19
def q11EdgeS004G026082P03LogPositive : QI := ⟨((1032643452759 : Rat) / 1099511627776), ((1032643452767 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082P03LogPositive_exact : logPos q11EdgeS004G026082P03LogArgument q11EdgeS004G026082P03LogK = q11EdgeS004G026082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P03LogArgument q11EdgeS004G026082P03LogK q11EdgeS004G026082P03LogDown q11EdgeS004G026082P03LogUp q11EdgeS004G026082P03LogY q11EdgeS004G026082P03LogH0 q11EdgeS004G026082P03LogP6 q11EdgeS004G026082P03LogPositive
    q11EdgeS004G026082P03LogDown_exact q11EdgeS004G026082P03LogUp_exact q11EdgeS004G026082P03LogY_exact q11EdgeS004G026082P03LogH0_exact q11EdgeS004G026082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P03LogDown = N3.frac (703108187109) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G026082P03LogUp = N3.frac (1406216374219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082P03LogY = N3.frac (153352373221) (1252864000997) := rfl
  have hBridge7 : q11EdgeS004G026082P03LogH0 = N3.frac (4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996) (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255) := rfl
  have hBridge8 : q11EdgeS004G026082P03LogP6 = N3.frac (169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041) (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (703108187109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703108187108 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1252864000997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252864000996 rfl
  have hInt15 : (0 : Int) * 1252864000997 ≤ (153352373221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153352373221 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G026082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153352373221 : Int) * (4740537655522112410783685591458411459991438849945527773630431642409718818519702704355541979086169633107311089027445371374996 : Int) * (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 : Int) = (726972699817831314036815817919250443912390639981645590661595155350143212055300615860294095856555262095589008068288760503287336539382116 : Int) * 1252864000997 * 4716767893561777332102878538362455899427554535662567422543303723767576753405481265242306581377121194152231260346994473379255 := rfl
  have hBridge21 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0) = N3.frac (726972699817831314036815817919250443912390639981645590661595155350143212055300615860294095856555262095589008068288760503287336539382116) (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (726972699817831314036815817919250443912390639981645590661595155350143212055300615860294095856555262095589008068288760503287336539382116 : Int) * (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 : Int) = (1453945399635662628073631635838500887824781279963291181323190310700286424110601231720588191713110524191178016136577521006574673078764232 : Int) * 1 * 5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) = N3.frac (1453945399635662628073631635838500887824781279963291181323190310700286424110601231720588191713110524191178016136577521006574673078764232) (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18739202260194554113149549781049294749285810076651282283952621216164451675141180845205101735797381651827350466159022129780984817592537752553027938816753138677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153352373221 : Int) * (169155458280407494124612246114619606001223320980422695074906073213217290355078768629385143889544035368782863024947111581416064509753041 : Int) * (18739202260194554113149549781049294749285810076651282283952621216164451675141180845205101735797381651827350466159022129780984817592537752553027938816753138677 : Int) = (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061 : Int) * 1252864000997 * 14957092106790787573654550350329890594675007944805102040590147439543377954763192991662461626409496489880052795633532045405050642626575799012767441 := rfl
  have hBridge31 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) = N3.frac (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061) (18739202260194554113149549781049294749285810076651282283952621216164451675141180845205101735797381651827350466159022129780984817592537752553027938816753138677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1252864000997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (153352373221 : Int) * (153352373221 : Int) * (1569668204994210816994009 : Int) = (23516950372512877914841 : Int) * 1252864000997 * 1252864000997 := rfl
  have hBridge36 : (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) = N3.frac (23516950372512877914841) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G026082P03LogY ^ 2) = (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogY) := pow_two q11EdgeS004G026082P03LogY
  have hBridge38 : (q11EdgeS004G026082P03LogY ^ 2) = N3.frac (23516950372512877914841) (1569668204994210816994009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1569668204994210816994009 - (23516950372512877914841 : Int) * 1) * (1569668204994210816994009 : Int) = (1546151254621697939079168 : Int) * 1 * 1569668204994210816994009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2)) = N3.frac (1546151254621697939079168) (1569668204994210816994009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18739202260194554113149549781049294749285810076651282283952621216164451675141180845205101735797381651827350466159022129780984817592537752553027938816753138677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1569668204994210816994009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18458449367212879802557566368302596058985480770819259368808428127304160303473085875728205481359022759047272448255046728064100726650432505508463730356654178304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1546151254621697939079168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061 : Int) * 1569668204994210816994009 * (18458449367212879802557566368302596058985480770819259368808428127304160303473085875728205481359022759047272448255046728064100726650432505508463730356654178304 : Int) = (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061 : Int) * 18739202260194554113149549781049294749285810076651282283952621216164451675141180845205101735797381651827350466159022129780984817592537752553027938816753138677 * (1546151254621697939079168 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))) = N3.frac (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061) (18458449367212879802557566368302596058985480770819259368808428127304160303473085875728205481359022759047272448255046728064100726650432505508463730356654178304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18458449367212879802557566368302596058985480770819259368808428127304160303473085875728205481359022759047272448255046728064100726650432505508463730356654178304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061 : Int) * (9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 : Int) = (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061 : Int) * 1 * 18458449367212879802557566368302596058985480770819259368808428127304160303473085875728205481359022759047272448255046728064100726650432505508463730356654178304 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2)))) = N3.frac (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061) (9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G026082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G026082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G026082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1406216374219 : Int) * 549755813888 - (703108187109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G026082P03LogUp - q11EdgeS004G026082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1406216374218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (703108187109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1406216374218 : Int) = (1 : Int) * 1099511627776 * (703108187109 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G026082P03LogUp - q11EdgeS004G026082P03LogDown) / q11EdgeS004G026082P03LogDown) = N3.frac (1) (1406216374218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1453945399635662628073631635838500887824781279963291181323190310700286424110601231720588191713110524191178016136577521006574673078764232 : Int) * 9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 - (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061 : Int) * 5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235) * (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) = (124889972431802488163512746266387371308118401445170152929762289636986833342439458671166535575558217485891851136163110229035190952569975088277840293834747600477 : Int) * 5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 * 9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) = N3.frac (124889972431802488163512746266387371308118401445170152929762289636986833342439458671166535575558217485891851136163110229035190952569975088277840293834747600477) (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G026082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((124889972431802488163512746266387371308118401445170152929762289636986833342439458671166535575558217485891851136163110229035190952569975088277840293834747600477 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360) * (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 : Int) = (45465143316515505760561622089477201191533104956709028303971364333285383150469614728667610564068363864477064216121652444373917894061274354161110846253578839745390221097061837 : Int) * 507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) + ((q11EdgeS004G026082P03LogK : Rat) * L2.lo)) = N3.frac (45465143316515505760561622089477201191533104956709028303971364333285383150469614728667610564068363864477064216121652444373917894061274354161110846253578839745390221097061837) (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1453945399635662628073631635838500887824781279963291181323190310700286424110601231720588191713110524191178016136577521006574673078764232 : Int) * 9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 + (25940390970586344910962901848076252963943570101558860769465674690912848620702362939706577213502144511388013983110610489019247852384660737971715061 : Int) * 5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235) * (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) = (124889972434655931170277244206593290511406789271203945640933764321628057558439872019443795498925940979377087032415791767177358106362092352040152975011636257187 : Int) * 5909468694902000185288832817193509850727772217497618743332873396850015094174878903041802014217045229423330896333151450461780426279117235 * 9229224683606439901278783184151298029492740385409629684404214063652080151736542937864102740679511379523636224127523364032050363325216252754231865178327089152 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) = N3.frac (124889972434655931170277244206593290511406789271203945640933764321628057558439872019443795498925940979377087032415791767177358106362092352040152975011636257187) (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1406216374218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((124889972434655931170277244206593290511406789271203945640933764321628057558439872019443795498925940979377087032415791767177358106362092352040152975011636257187 : Int) * 1406216374218 + (1 : Int) * 507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360) * (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) = (124889972435016905033834078236400244854714987263201522508106595204621711734883310159839706112164339479956203637658472985156199020855934997783111161565591052707 : Int) * 507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 * 1406216374218 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) + ((q11EdgeS004G026082P03LogUp - q11EdgeS004G026082P03LogDown) / q11EdgeS004G026082P03LogDown)) = N3.frac (124889972435016905033834078236400244854714987263201522508106595204621711734883310159839706112164339479956203637658472985156199020855934997783111161565591052707) (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G026082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((124889972435016905033834078236400244854714987263201522508106595204621711734883310159839706112164339479956203637658472985156199020855934997783111161565591052707 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360) * (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 : Int) = (45465143316822056441754872681481140604715069725420088920461385684988302922149119434304019841502868550417508986193896695815378318542949854508919077389302940443049022422364723 : Int) * 507607357598354194570333075128321391622100721197529632642231773500864408345509861582525650737373125873799992327013785021762769982886893901482752584807989903360 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) + ((q11EdgeS004G026082P03LogUp - q11EdgeS004G026082P03LogDown) / q11EdgeS004G026082P03LogDown)) + ((q11EdgeS004G026082P03LogK : Rat) * L2.hi)) = N3.frac (45465143316822056441754872681481140604715069725420088920461385684988302922149119434304019841502868550417508986193896695815378318542949854508919077389302940443049022422364723) (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1032643452759 : Int) * 48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 ≤ (45465143316515505760561622089477201191533104956709028303971364333285383150469614728667610564068363864477064216121652444373917894061274354161110846253578839745390221097061837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18406614425173792906077303751363706089198339627847865562349385074689502004152856709057333947120304818739533212511554348118627300094865623537587038047223390742996890798784512 rfl
  have hInt114 : (45465143316515505760561622089477201191533104956709028303971364333285383150469614728667610564068363864477064216121652444373917894061274354161110846253578839745390221097061837 : Int) * 1099511627776 < ((1032643452759 : Int)+1) * 48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30002595550865539919615166334573926626227220483916053566281422182091542798084640771575986931611720887914061026438582315486373194183745931703306572411912609257003109201215487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) + ((q11EdgeS004G026082P03LogK : Rat) * L2.lo))) = N3.frac (1032643452759) 1099511627776 := root129_rdn_cert (1032643452759 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1032643452767 : Int)-1) * 48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 < (45465143316822056441754872681481140604715069725420088920461385684988302922149119434304019841502868550417508986193896695815378318542949854508919077389302940443049022422364723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16598183067531051565157087141984591612601030697849875733806842008488672660230460988384320262674215407723699559719383399414574311382467106782582907349837268179759172889346047 rfl
  have hInt118 : (45465143316822056441754872681481140604715069725420088920461385684988302922149119434304019841502868550417508986193896695815378318542949854508919077389302940443049022422364723 : Int) * 1099511627776 ≤ (1032643452767 : Int) * 48409209976039332825692470085937632715425560111763919128630807256781044802237497480633320878732025706653594238950136663605000494278611555240893610459136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31811026908508281260535382943953041102824529413914043394823965248292372142007036492249000616057810298929894679230753264190426182896144448458310703109298731820240827110653952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) + ((q11EdgeS004G026082P03LogUp - q11EdgeS004G026082P03LogDown) / q11EdgeS004G026082P03LogDown)) + ((q11EdgeS004G026082P03LogK : Rat) * L2.hi))) = N3.frac (1032643452767) 1099511627776 := root129_rup_cert (1032643452767 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G026082P03LogPositive.lo = N3.frac (1032643452759) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G026082P03LogPositive.hi = N3.frac (1032643452767) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1032643452759 : Int) * 1099511627776 = (1032643452759 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) + ((q11EdgeS004G026082P03LogK : Rat) * L2.lo))) = q11EdgeS004G026082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1032643452767 : Int) * 1099511627776 = (1032643452767 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P03LogY * q11EdgeS004G026082P03LogP6) / ((1 : Rat) - (q11EdgeS004G026082P03LogY ^ 2))))) + ((q11EdgeS004G026082P03LogUp - q11EdgeS004G026082P03LogDown) / q11EdgeS004G026082P03LogDown)) + ((q11EdgeS004G026082P03LogK : Rat) * L2.hi))) = q11EdgeS004G026082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G026082P03LogValue : QI := ⟨((1032643452759 : Rat) / 1099511627776), ((1032643452767 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082P03LogValue_exact : logI q11EdgeS004G026082P03LogArgument = q11EdgeS004G026082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P03LogArgument q11EdgeS004G026082P03LogK q11EdgeS004G026082P03LogPositive q11EdgeS004G026082P03LogValue q11EdgeS004G026082P03LogK_exact q11EdgeS004G026082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P03LogArgument = N3.frac (5784729201420206024682091304968892197463521) (2261521461813656721047863268164379626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2261521461813656721047863268164379626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2261521461813656721047863268164379626562499 rfl
  have hInt7 : (0 : Int) * 2261521461813656721047863268164379626562500 < (5784729201420206024682091304968892197463521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5784729201420206024682091304968892197463520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P03LogPositive.lo = N3.frac (1032643452759) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G026082P03LogPositive.hi = N3.frac (1032643452767) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G026082P03LogValue.lo = N3.frac (1032643452759) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G026082P03LogValue.hi = N3.frac (1032643452767) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1032643452759 : Int) * 1099511627776 = (1032643452759 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G026082P03LogPositive.lo = q11EdgeS004G026082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1032643452767 : Int) * 1099511627776 = (1032643452767 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G026082P03LogPositive.hi = q11EdgeS004G026082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P03AtanMagnitude : Rat := ((2029976655770578929039 : Rat) / 1289931772787500000000)
def q11EdgeS004G026082P03AtanReduced : Rat := ((1289931772787500000000 : Rat) / 2029976655770578929039)
def q11EdgeS004G026082P03AtanRatio : Rat := ((-930202876161736787117 : Rat) / 11989701941444815716156)
def q11EdgeS004G026082P03AtanDown : Rat := ((-85303945297 : Rat) / 1099511627776)
def q11EdgeS004G026082P03AtanUp : Rat := ((-5331496581 : Rat) / 68719476736)
def q11EdgeS004G026082P03AtanIndex : Nat := 3
theorem q11EdgeS004G026082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P03AtanArgument = q11EdgeS004G026082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P03AtanArgument = N3.frac (2029976655770578929039) (1289931772787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1289931772787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289931772787499999999 rfl
  have hInt5 : (0 : Int) * 1289931772787500000000 ≤ (2029976655770578929039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029976655770578929039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P03AtanMagnitude = N3.frac (2029976655770578929039) (1289931772787500000000) := rfl
  have hInt8 : (1289931772787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1289931772787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2029976655770578929039 : Int) * 1289931772787500000000 = (2029976655770578929039 : Int) * 1289931772787500000000 := rfl
  have hBridge11 : q11EdgeS004G026082P03AtanArgument = q11EdgeS004G026082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P03AtanMagnitude = q11EdgeS004G026082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P03AtanMagnitude = N3.frac (2029976655770578929039) (1289931772787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1289931772787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289931772787499999999 rfl
  have hInt5 : (1 : Int) * 1289931772787500000000 < (2029976655770578929039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740044882983078929038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1289931772787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2029976655770578929039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2029976655770578929039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1289931772787500000000 * (2029976655770578929039 : Int) = (1289931772787500000000 : Int) * 1 * (2029976655770578929039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082P03AtanMagnitude) = N3.frac (1289931772787500000000) (2029976655770578929039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082P03AtanReduced = N3.frac (1289931772787500000000) (2029976655770578929039) := rfl
  have hInt14 : (2029976655770578929039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2029976655770578929039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1289931772787500000000 : Int) * 2029976655770578929039 = (1289931772787500000000 : Int) * 2029976655770578929039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082P03AtanMagnitude) = q11EdgeS004G026082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082P03AtanIndex_exact : atIdx q11EdgeS004G026082P03AtanReduced = q11EdgeS004G026082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P03AtanReduced = N3.frac (1289931772787500000000) (2029976655770578929039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2029976655770578929039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2029976655770578929038 rfl
  have hInt12 : (1 : Int) * 2029976655770578929039 ≤ (1289931772787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8289477526529421070961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2029976655770578929039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2029976655770578929038 rfl
  have hInt24 : (3 : Int) * 2029976655770578929039 ≤ (1289931772787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4229524214988263212883 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2029976655770578929039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2029976655770578929038 rfl
  have hInt36 : (5 : Int) * 2029976655770578929039 ≤ (1289931772787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169570903447105354805 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G026082P03AtanIndex]
theorem q11EdgeS004G026082P03AtanRatio_exact : (q11EdgeS004G026082P03AtanReduced - (q11EdgeS004G026082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P03AtanReduced * ((q11EdgeS004G026082P03AtanIndex : Rat) / 4)) = q11EdgeS004G026082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P03AtanReduced = N3.frac (1289931772787500000000) (2029976655770578929039) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G026082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G026082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2029976655770578929039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8119906623082315716156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1289931772787500000000 : Int) * 4 - (3 : Int) * 2029976655770578929039) * (8119906623082315716156 : Int) = (-930202876161736787117 : Int) * 2029976655770578929039 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082P03AtanReduced - ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-930202876161736787117) (8119906623082315716156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2029976655770578929039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (676658885256859643013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1289931772787500000000 : Int) * (3 : Int) * (676658885256859643013 : Int) = (322482943196875000000 : Int) * 2029976655770578929039 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082P03AtanReduced * ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (322482943196875000000) (676658885256859643013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (676658885256859643013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (676658885256859643013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 676658885256859643013 + (322482943196875000000 : Int) * 1) * (676658885256859643013 : Int) = (999141828453734643013 : Int) * 1 * 676658885256859643013 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P03AtanReduced * ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (999141828453734643013) (676658885256859643013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8119906623082315716156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (676658885256859643013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11989701941444815716156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (999141828453734643013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-930202876161736787117 : Int) * 676658885256859643013 * (11989701941444815716156 : Int) = (-930202876161736787117 : Int) * 8119906623082315716156 * (999141828453734643013 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P03AtanReduced - ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P03AtanReduced * ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-930202876161736787117) (11989701941444815716156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P03AtanRatio = N3.frac (-930202876161736787117) (11989701941444815716156) := rfl
  have hInt35 : (11989701941444815716156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11989701941444815716156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-930202876161736787117 : Int) * 11989701941444815716156 = (-930202876161736787117 : Int) * 11989701941444815716156 := rfl
  have hBridge38 : ((q11EdgeS004G026082P03AtanReduced - ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P03AtanReduced * ((q11EdgeS004G026082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P03AtanDown_exact : rdn q11EdgeS004G026082P03AtanRatio = q11EdgeS004G026082P03AtanDown := by
  have hBridge1 : q11EdgeS004G026082P03AtanRatio = N3.frac (-930202876161736787117) (11989701941444815716156) := rfl
  have hInt2 : 0 < (11989701941444815716156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-85303945297 : Int) * 11989701941444815716156 ≤ (-930202876161736787117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9835095144944246956540 rfl
  have hInt4 : (-930202876161736787117 : Int) * 1099511627776 < ((-85303945297 : Int)+1) * 11989701941444815716156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2154606796500568759615 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P03AtanRatio) = N3.frac (-85303945297) 1099511627776 := root129_rdn_cert (-85303945297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85303945297 : Int) * 1099511627776 = (-85303945297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P03AtanRatio) = q11EdgeS004G026082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P03AtanUp_exact : rup q11EdgeS004G026082P03AtanRatio = q11EdgeS004G026082P03AtanUp := by
  have hBridge1 : q11EdgeS004G026082P03AtanRatio = N3.frac (-930202876161736787117) (11989701941444815716156) := rfl
  have hInt2 : 0 < (11989701941444815716156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-85303945296 : Int)-1) * 11989701941444815716156 < (-930202876161736787117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9835095144944246956539 rfl
  have hInt4 : (-930202876161736787117 : Int) * 1099511627776 ≤ (-85303945296 : Int) * 11989701941444815716156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2154606796500568759616 rfl
  have hBridge5 : (rup q11EdgeS004G026082P03AtanRatio) = N3.frac (-85303945296) 1099511627776 := root129_rup_cert (-85303945296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P03AtanUp = N3.frac (-5331496581) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85303945296 : Int) * 68719476736 = (-5331496581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P03AtanRatio) = q11EdgeS004G026082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P03AtanH0 : Rat := ((8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G026082P03AtanH1 : Rat := ((2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G026082P03AtanH2 : Rat := ((1219185214398766179578268970532469443019111766249435806856487893505040888613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G026082P03AtanH3 : Rat := ((144014623884820917522167706963083619587828592892159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G026082P03AtanH4 : Rat := ((13232693148011818806004055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G026082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P03AtanP1 : Rat := ((7276763083233568418209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082P03AtanP2 : Rat := ((52951280969510908975010466562678654322767681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082P03AtanP3 : Rat := ((385313926568865177933318519587568913552298166130458070386157103329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082P03AtanP4 : Rat := ((2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082P03AtanP5 : Rat := ((20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082P03AtanP6 : Rat := ((148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082P03AtanH6_exact : hsum (-q11EdgeS004G026082P03AtanDown ^ 2) 6 0 = q11EdgeS004G026082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge8 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (-7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P03AtanH5_exact : hsum (-q11EdgeS004G026082P03AtanDown ^ 2) 5 1 = q11EdgeS004G026082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge8 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (-7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7276763083233568418209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH6)) = q11EdgeS004G026082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P03AtanDown ^ 2) 5 0 q11EdgeS004G026082P03AtanH6 q11EdgeS004G026082P03AtanH5 q11EdgeS004G026082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_372873f7f93ee546 : q11EdgeS004G026082P03AtanH4 = N3.frac (13232693148011818806004055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanH4_exact : hsum (-q11EdgeS004G026082P03AtanDown ^ 2) 4 2 = q11EdgeS004G026082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge8 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (-7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P03AtanH4 = N3.frac (13232693148011818806004055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_372873f7f93ee546
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7276763083233568418209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7276763083233568418209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH5) = N3.frac (-7276763083233568418209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7276763083233568418209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13232693148011818806004055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH5)) = N3.frac (13232693148011818806004055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13232693148011818806004055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13232693148011818806004055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH5)) = q11EdgeS004G026082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P03AtanDown ^ 2) 4 1 q11EdgeS004G026082P03AtanH5 q11EdgeS004G026082P03AtanH4 q11EdgeS004G026082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78c719db25614837 : q11EdgeS004G026082P03AtanH3 = N3.frac (144014623884820917522167706963083619587828592892159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanH3_exact : hsum (-q11EdgeS004G026082P03AtanDown ^ 2) 3 3 = q11EdgeS004G026082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge8 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (-7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P03AtanH3 = N3.frac (144014623884820917522167706963083619587828592892159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c719db25614837
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P03AtanH4 = N3.frac (13232693148011818806004055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_372873f7f93ee546
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7276763083233568418209 : Int) * (13232693148011818806004055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-96291172991210197142441639404057051158389837495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH4) = N3.frac (-96291172991210197142441639404057051158389837495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-96291172991210197142441639404057051158389837495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144014623884820917522167706963083619587828592892159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH4)) = N3.frac (144014623884820917522167706963083619587828592892159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144014623884820917522167706963083619587828592892159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144014623884820917522167706963083619587828592892159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH4)) = q11EdgeS004G026082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P03AtanDown ^ 2) 3 2 q11EdgeS004G026082P03AtanH4 q11EdgeS004G026082P03AtanH3 q11EdgeS004G026082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba6ff7242a53f17f : q11EdgeS004G026082P03AtanH2 = N3.frac (1219185214398766179578268970532469443019111766249435806856487893505040888613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanH2_exact : hsum (-q11EdgeS004G026082P03AtanDown ^ 2) 2 4 = q11EdgeS004G026082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge8 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (-7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P03AtanH2 = N3.frac (1219185214398766179578268970532469443019111766249435806856487893505040888613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba6ff7242a53f17f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P03AtanH3 = N3.frac (144014623884820917522167706963083619587828592892159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c719db25614837
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7276763083233568418209 : Int) * (144014623884820917522167706963083619587828592892159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1047960298530832164591239496474617689866914857073626224357040798148923231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH3) = N3.frac (-1047960298530832164591239496474617689866914857073626224357040798148923231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1047960298530832164591239496474617689866914857073626224357040798148923231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219185214398766179578268970532469443019111766249435806856487893505040888613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH3)) = N3.frac (1219185214398766179578268970532469443019111766249435806856487893505040888613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219185214398766179578268970532469443019111766249435806856487893505040888613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219185214398766179578268970532469443019111766249435806856487893505040888613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH3)) = q11EdgeS004G026082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P03AtanDown ^ 2) 2 3 q11EdgeS004G026082P03AtanH3 q11EdgeS004G026082P03AtanH2 q11EdgeS004G026082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5633ee16b2d0ca9e : q11EdgeS004G026082P03AtanH1 = N3.frac (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanH1_exact : hsum (-q11EdgeS004G026082P03AtanDown ^ 2) 1 5 = q11EdgeS004G026082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge8 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (-7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P03AtanH1 = N3.frac (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5633ee16b2d0ca9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P03AtanH2 = N3.frac (1219185214398766179578268970532469443019111766249435806856487893505040888613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba6ff7242a53f17f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7276763083233568418209 : Int) * (1219185214398766179578268970532469443019111766249435806856487893505040888613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8871721959761144938335016501340430817944660284375421041510670256440072526619724319000206169954117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH2) = N3.frac (-8871721959761144938335016501340430817944660284375421041510670256440072526619724319000206169954117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8871721959761144938335016501340430817944660284375421041510670256440072526619724319000206169954117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH2)) = N3.frac (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH2)) = q11EdgeS004G026082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P03AtanDown ^ 2) 1 4 q11EdgeS004G026082P03AtanH2 q11EdgeS004G026082P03AtanH1 q11EdgeS004G026082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_63f54964c3df2c3a : q11EdgeS004G026082P03AtanH0 = N3.frac (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanH0_exact : hsum (-q11EdgeS004G026082P03AtanDown ^ 2) 0 6 = q11EdgeS004G026082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge8 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (-7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P03AtanH0 = N3.frac (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63f54964c3df2c3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P03AtanH1 = N3.frac (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5633ee16b2d0ca9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7276763083233568418209 : Int) * (2458193304528890000227915054124492261548179063037558528247322386778223710750020110957521004241791163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17887690289847759782417121325208843943630846110680305037999902481907210741720480792729873171195039190066683870314824487067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH1) = N3.frac (-17887690289847759782417121325208843943630846110680305037999902481907210741720480792729873171195039190066683870314824487067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17887690289847759782417121325208843943630846110680305037999902481907210741720480792729873171195039190066683870314824487067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH1)) = N3.frac (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P03AtanDown ^ 2)) * q11EdgeS004G026082P03AtanH1)) = q11EdgeS004G026082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P03AtanDown ^ 2) 0 5 q11EdgeS004G026082P03AtanH1 q11EdgeS004G026082P03AtanH0 q11EdgeS004G026082P03AtanH1_exact hBridge33
theorem q11EdgeS004G026082P03AtanP0_exact : (q11EdgeS004G026082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be12298ab59d3792 : q11EdgeS004G026082P03AtanP1 = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanP1_exact : (q11EdgeS004G026082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P03AtanP1 = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be12298ab59d3792
  have hBridge2 : q11EdgeS004G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge10 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7276763083233568418209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03AtanP0 * (q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7276763083233568418209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7276763083233568418209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P03AtanP0 * (q11EdgeS004G026082P03AtanDown ^ 2)) = q11EdgeS004G026082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03AtanDown ^ 2) 0 q11EdgeS004G026082P03AtanP0 q11EdgeS004G026082P03AtanP1 q11EdgeS004G026082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0e5422c1679a33b : q11EdgeS004G026082P03AtanP2 = N3.frac (52951280969510908975010466562678654322767681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanP2_exact : (q11EdgeS004G026082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P03AtanP2 = N3.frac (52951280969510908975010466562678654322767681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0e5422c1679a33b
  have hBridge2 : q11EdgeS004G026082P03AtanP1 = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be12298ab59d3792
  have hBridge3 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge10 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7276763083233568418209 : Int) * (7276763083233568418209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (52951280969510908975010466562678654322767681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03AtanP1 * (q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (52951280969510908975010466562678654322767681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52951280969510908975010466562678654322767681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (52951280969510908975010466562678654322767681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P03AtanP1 * (q11EdgeS004G026082P03AtanDown ^ 2)) = q11EdgeS004G026082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03AtanDown ^ 2) 1 q11EdgeS004G026082P03AtanP1 q11EdgeS004G026082P03AtanP2 q11EdgeS004G026082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e794dabe314d55d7 : q11EdgeS004G026082P03AtanP3 = N3.frac (385313926568865177933318519587568913552298166130458070386157103329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanP3_exact : (q11EdgeS004G026082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P03AtanP3 = N3.frac (385313926568865177933318519587568913552298166130458070386157103329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e794dabe314d55d7
  have hBridge2 : q11EdgeS004G026082P03AtanP2 = N3.frac (52951280969510908975010466562678654322767681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0e5422c1679a33b
  have hBridge3 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge10 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52951280969510908975010466562678654322767681 : Int) * (7276763083233568418209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (385313926568865177933318519587568913552298166130458070386157103329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03AtanP2 * (q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (385313926568865177933318519587568913552298166130458070386157103329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385313926568865177933318519587568913552298166130458070386157103329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (385313926568865177933318519587568913552298166130458070386157103329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P03AtanP2 * (q11EdgeS004G026082P03AtanDown ^ 2)) = q11EdgeS004G026082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03AtanDown ^ 2) 2 q11EdgeS004G026082P03AtanP2 q11EdgeS004G026082P03AtanP3 q11EdgeS004G026082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e64c409770415531 : q11EdgeS004G026082P03AtanP4 = N3.frac (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanP4_exact : (q11EdgeS004G026082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P03AtanP4 = N3.frac (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e64c409770415531
  have hBridge2 : q11EdgeS004G026082P03AtanP3 = N3.frac (385313926568865177933318519587568913552298166130458070386157103329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e794dabe314d55d7
  have hBridge3 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge10 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385313926568865177933318519587568913552298166130458070386157103329 : Int) * (7276763083233568418209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03AtanP3 * (q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P03AtanP3 * (q11EdgeS004G026082P03AtanDown ^ 2)) = q11EdgeS004G026082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03AtanDown ^ 2) 3 q11EdgeS004G026082P03AtanP3 q11EdgeS004G026082P03AtanP4 q11EdgeS004G026082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d9ecadcccccfe829 : q11EdgeS004G026082P03AtanP5 = N3.frac (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanP5_exact : (q11EdgeS004G026082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P03AtanP5 = N3.frac (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9ecadcccccfe829
  have hBridge2 : q11EdgeS004G026082P03AtanP4 = N3.frac (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e64c409770415531
  have hBridge3 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge10 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2803838156312088148331987057333100394154015739304909194325226153579376703741723898117761 : Int) * (7276763083233568418209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03AtanP4 * (q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P03AtanP4 * (q11EdgeS004G026082P03AtanDown ^ 2)) = q11EdgeS004G026082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03AtanDown ^ 2) 4 q11EdgeS004G026082P03AtanP4 q11EdgeS004G026082P03AtanP5 q11EdgeS004G026082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac19fce55bf73756 : q11EdgeS004G026082P03AtanP6 = N3.frac (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanP6_exact : (q11EdgeS004G026082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P03AtanP6 = N3.frac (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac19fce55bf73756
  have hBridge2 : q11EdgeS004G026082P03AtanP5 = N3.frac (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9ecadcccccfe829
  have hBridge3 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85303945297 : Int) * (-85303945297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7276763083233568418209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P03AtanDown ^ 2) = (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanDown) := pow_two q11EdgeS004G026082P03AtanDown
  have hBridge10 : (q11EdgeS004G026082P03AtanDown ^ 2) = N3.frac (7276763083233568418209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20402865987213474507507884764586987360891843601055263192887816119659420379735736748819275293975341909178710049 : Int) * (7276763083233568418209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P03AtanP5 * (q11EdgeS004G026082P03AtanDown ^ 2)) = N3.frac (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P03AtanP5 * (q11EdgeS004G026082P03AtanDown ^ 2)) = q11EdgeS004G026082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P03AtanDown ^ 2) 5 q11EdgeS004G026082P03AtanP5 q11EdgeS004G026082P03AtanP6 q11EdgeS004G026082P03AtanP5_exact hBridge19
def q11EdgeS004G026082P03AtanSeries : QI := ⟨((-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633 : Rat) / (45045 * 2 ^ 520)), ((-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G026082P03AtanShifted : QI := ⟨((8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G026082P03AtanPositive : QI := ⟨((14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G026082P03AtanValue : QI := ⟨((1104705281589 : Rat) / 1099511627776), ((1104705281591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8a7e278d7a4517df : q11EdgeS004G026082P03AtanSeries.lo = N3.frac (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5eb078703c087b83 : q11EdgeS004G026082P03AtanSeries.hi = N3.frac (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanSeries_exact : atser q11EdgeS004G026082P03AtanRatio = q11EdgeS004G026082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P03AtanRatio q11EdgeS004G026082P03AtanDown q11EdgeS004G026082P03AtanUp q11EdgeS004G026082P03AtanH0 q11EdgeS004G026082P03AtanP6 q11EdgeS004G026082P03AtanSeries
    q11EdgeS004G026082P03AtanDown_exact q11EdgeS004G026082P03AtanUp_exact q11EdgeS004G026082P03AtanH0_exact q11EdgeS004G026082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P03AtanDown = N3.frac (-85303945297) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P03AtanUp = N3.frac (-5331496581) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G026082P03AtanH0 = N3.frac (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63f54964c3df2c3a
  have hBridge7 : q11EdgeS004G026082P03AtanP6 = N3.frac (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac19fce55bf73756
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-85303945297 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85303945296 rfl
  have hBridge11 : q11EdgeS004G026082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-85303945297 : Int) * (8929608137281290503375342809665227300608799726042579166920234767931436799546634258598991275944482546735337807015255240060773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-761730804066289271401495836894304832534204026627164759547755538606020774595138843195994503662548371175682502226445275842636782947534581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanH0) = N3.frac (-761730804066289271401495836894304832534204026627164759547755538606020774595138843195994503662548371175682502226445275842636782947534581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082P03AtanDown) = N3.frac (85303945297) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-85303945297) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (85303945297 : Int) * (148466822007916826471958640646694297308985398449036902382283064767186966822296153555515200447864690795837910211301138511443982882241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12664805662982772666289801386172091041527544735868392563152603538869625058380505002833180711656639484105976487943630030774037524266490656770577 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082P03AtanDown) * q11EdgeS004G026082P03AtanP6) = N3.frac (12664805662982772666289801386172091041527544735868392563152603538869625058380505002833180711656639484105976487943630030774037524266490656770577) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12664805662982772666289801386172091041527544735868392563152603538869625058380505002833180711656639484105976487943630030774037524266490656770577 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12664805662982772666289801386172091041527544735868392563152603538869625058380505002833180711656639484105976487943630030774037524266490656770577 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082P03AtanDown) * q11EdgeS004G026082P03AtanP6) / (13 : Rat)) = N3.frac (12664805662982772666289801386172091041527544735868392563152603538869625058380505002833180711656639484105976487943630030774037524266490656770577) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-761730804066289271401495836894304832534204026627164759547755538606020774595138843195994503662548371175682502226445275842636782947534581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12664805662982772666289801386172091041527544735868392563152603538869625058380505002833180711656639484105976487943630030774037524266490656770577 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanH0) - (((-q11EdgeS004G026082P03AtanDown) * q11EdgeS004G026082P03AtanP6) / (13 : Rat))) = N3.frac (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-761730804066289271401495836894304832534204026627164759547755538606020774595138843195994503662548371175682502226445275842636782947534581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12664805662982772666289801386172091041527544735868392563152603538869625058380505002833180711656639484105976487943630030774037524266490656770577 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11971388476210096537677901955891132139738217115259923488341230342386409777903105048841409814408610508444194645768224143338772756613913420701821713595789855490023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanH0) + (((-q11EdgeS004G026082P03AtanDown) * q11EdgeS004G026082P03AtanP6) / (13 : Rat))) = N3.frac (-11971388476210096537677901955891132139738217115259923488341230342386409777903105048841409814408610508444194645768224143338772756613913420701821713595789855490023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5331496581 : Int) * 1099511627776 - (-85303945297 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G026082P03AtanUp - q11EdgeS004G026082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11971388476210096537677901955891132139738217115259923488341230342386409777903105048841409814408610508444194645768224143338772756613913420701821713595789855490023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanH0) + (((-q11EdgeS004G026082P03AtanDown) * q11EdgeS004G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P03AtanUp - q11EdgeS004G026082P03AtanDown)) = N3.frac (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082P03AtanSeries.lo = N3.frac (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a7e278d7a4517df
  have hBridge53 : q11EdgeS004G026082P03AtanSeries.hi = N3.frac (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eb078703c087b83
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanH0) - (((-q11EdgeS004G026082P03AtanDown) * q11EdgeS004G026082P03AtanP6) / (13 : Rat))) = q11EdgeS004G026082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082P03AtanDown * q11EdgeS004G026082P03AtanH0) + (((-q11EdgeS004G026082P03AtanDown) * q11EdgeS004G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P03AtanUp - q11EdgeS004G026082P03AtanDown)) = q11EdgeS004G026082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8b8b45594ce47109 : q11EdgeS004G026082P03AtanShifted.lo = N3.frac (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dc0bd6cb27ba1b5 : q11EdgeS004G026082P03AtanShifted.hi = N3.frac (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanShifted_exact : atanS q11EdgeS004G026082P03AtanReduced = q11EdgeS004G026082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P03AtanReduced q11EdgeS004G026082P03AtanRatio q11EdgeS004G026082P03AtanIndex q11EdgeS004G026082P03AtanSeries q11EdgeS004G026082P03AtanShifted
    q11EdgeS004G026082P03AtanIndex_exact q11EdgeS004G026082P03AtanRatio_exact q11EdgeS004G026082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P03AtanSeries.lo = N3.frac (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a7e278d7a4517df
  have hBridge9 : q11EdgeS004G026082P03AtanSeries.hi = N3.frac (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eb078703c087b83
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11971388476210184304781146426505709528061823287850841274226249910346872425445629415343064391308280142386526426279848997755834205970026684781864880376041275588633 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G026082P03AtanSeries.lo) = N3.frac (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11971388476069477374228918085828548092522183939017477885004886716895959052656780178866273472050291320031699649927329739226408995285587966637348172784168014512103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G026082P03AtanSeries.hi) = N3.frac (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P03AtanShifted.lo = N3.frac (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8b45594ce47109
  have hBridge21 : q11EdgeS004G026082P03AtanShifted.hi = N3.frac (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dc0bd6cb27ba1b5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G026082P03AtanSeries.lo) = q11EdgeS004G026082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G026082P03AtanSeries.hi) = q11EdgeS004G026082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c569c9dbb000ad79 : q11EdgeS004G026082P03AtanPositive.lo = N3.frac (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61707c9cc6a6d228 : q11EdgeS004G026082P03AtanPositive.hi = N3.frac (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P03AtanPositive_exact : atanP q11EdgeS004G026082P03AtanMagnitude = q11EdgeS004G026082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P03AtanMagnitude q11EdgeS004G026082P03AtanReduced q11EdgeS004G026082P03AtanShifted q11EdgeS004G026082P03AtanPositive
    q11EdgeS004G026082P03AtanReduced_exact q11EdgeS004G026082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P03AtanMagnitude = N3.frac (2029976655770578929039) (1289931772787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1289931772787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289931772787499999999 rfl
  have hInt7 : (1 : Int) * 1289931772787500000000 < (2029976655770578929039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740044882983078929038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082P03AtanShifted.lo = N3.frac (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8b45594ce47109
  have hBridge24 : q11EdgeS004G026082P03AtanShifted.hi = N3.frac (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dc0bd6cb27ba1b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8346735550676811595526804107775158420205212859651176089005118723480839528422817055842855603757655251736377733840770724675335120426749997635196080710599908131910458439831513801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P03AtanShifted.hi) = N3.frac (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8346735550663392736931257314221095281925744398654483997258090940087133114307680333303306985860043392339561754278076473734640181113075705474240862627542802191396971715723138359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P03AtanShifted.lo) = N3.frac (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082P03AtanPositive.lo = N3.frac (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c569c9dbb000ad79
  have hBridge46 : q11EdgeS004G026082P03AtanPositive.hi = N3.frac (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61707c9cc6a6d228
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P03AtanShifted.hi) = q11EdgeS004G026082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P03AtanShifted.lo) = q11EdgeS004G026082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082P03AtanValue_exact : atanI q11EdgeS004G026082P03AtanArgument = q11EdgeS004G026082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P03AtanArgument q11EdgeS004G026082P03AtanMagnitude q11EdgeS004G026082P03AtanPositive q11EdgeS004G026082P03AtanValue
    q11EdgeS004G026082P03AtanMagnitude_exact q11EdgeS004G026082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P03AtanArgument = N3.frac (2029976655770578929039) (1289931772787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1289931772787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289931772787499999999 rfl
  have hInt7 : (0 : Int) * 1289931772787500000000 ≤ (2029976655770578929039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029976655770578929039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P03AtanPositive.lo = N3.frac (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c569c9dbb000ad79
  have hBridge10 : q11EdgeS004G026082P03AtanPositive.hi = N3.frac (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61707c9cc6a6d228
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1104705281589 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3954570073611136706987571649385223695466691192165712793030076279253580200586977427164432517988055464162568402570176553551386188465501791302043565434813624143018649228970819584 rfl
  have hInt13 : (14814637427783685334446164520090240036724219954280750468882663603191777625761884596765750343942232099750299092157082369734894095032982097771907691268015036011574461292314498359 : Int) * 1099511627776 < ((1104705281589 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10790417919657034346486841339974696685693172904235272551197409688335454485317879105307257612893979811723600666082417786309632943645438961706674787091530567856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P03AtanPositive.lo) = N3.frac (1104705281589) 1099511627776 := root129_rdn_cert (1104705281589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1104705281591 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3963773218690018608997856513842929696319337377119783855477805064459879902254979824125873262949674471002209294045369146908703774060996001624410423722688071977612876039151681535 rfl
  have hInt17 : (14814637427797104193115436253610644030271060480224242162535490707067488966598158749143244135269368241809473522374186797055019879689919361632168005011626845717131539779054594761 : Int) * 1099511627776 ≤ (1104705281591 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10781214774578152444476556475516990684840526719281201488749680903129154783649876708345816867932360804883959774607225192952315358049944751384307928803656120022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G026082P03AtanPositive.hi) = N3.frac (1104705281591) 1099511627776 := root129_rup_cert (1104705281591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P03AtanValue.lo = N3.frac (1104705281589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G026082P03AtanValue.hi = N3.frac (1104705281591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1104705281589 : Int) * 1099511627776 = (1104705281589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P03AtanPositive.lo) = q11EdgeS004G026082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1104705281591 : Int) * 1099511627776 = (1104705281591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P03AtanPositive.hi) = q11EdgeS004G026082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P03 : EV := ⟨⟨((160345026569 : Rat) / 1099511627776), ((160345026577 : Rat) / 1099511627776)⟩, ⟨((1032643452759 : Rat) / 2199023255552), ((1032643452767 : Rat) / 2199023255552)⟩, ⟨((1104705281589 : Rat) / 1099511627776), ((1104705281591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082P03AtU_exact : edge q11EdgeS004G026082P03U q11EdgeS004G026082Y = q11EdgeS004G026082P03 := by
  refine q11Edge082_exact q11EdgeS004G026082P03U q11EdgeS004G026082Y q11EdgeS004G026082P03LogArgument q11EdgeS004G026082P03AtanArgument q11EdgeS004G026082P03LogValue q11EdgeS004G026082P03AtanValue q11EdgeS004G026082P03
    q11EdgeS004G026082P03LogArgument_exact q11EdgeS004G026082P03AtanArgument_exact q11EdgeS004G026082P03LogValue_exact q11EdgeS004G026082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P03U = N3.frac (2029976655770578929039) (1503835583371286211250) := rfl
  have hBridge5 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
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
  have hInt17 : 0 < (1503835583371286211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1503835583371286211249 rfl
  have hInt18 : (0 : Int) * 1503835583371286211250 ≤ (2029976655770578929039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029976655770578929039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P03LogValue.lo = N3.frac (1032643452759) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G026082P03LogValue.hi = N3.frac (1032643452767) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1032643452759 : Int) * (2199023255552 : Int) = (1032643452759 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.lo) = N3.frac (1032643452759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1032643452767 : Int) * (2199023255552 : Int) = (1032643452767 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.hi) = N3.frac (1032643452767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P03AtanValue.lo = N3.frac (1104705281589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082P03AtanValue.hi = N3.frac (1104705281591) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1032643452759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1166379802793 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1166379802793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2029976655770578929039 : Int) * (-1166379802793 : Int) * (3306969420360066919820542607360000 : Int) = (-2367723771432081496703949961005927 : Int) * 1503835583371286211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2367723771432081496703949961005927) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (1104705281589 : Int) * (10334279438625209124439195648 : Int) = (8906215264298832218495859375 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.lo) = N3.frac (8906215264298832218495859375) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2367723771432081496703949961005927 : Int) * 10334279438625209124439195648 + (8906215264298832218495859375 : Int) * 3306969420360066919820542607360000) * (3306969420360066919820542607360000 : Int) = (482265113143544813214725038994073 : Int) * 3306969420360066919820542607360000 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.lo)) = N3.frac (482265113143544813214725038994073) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1032643452767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1166379802785 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1166379802785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1503835583371286211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (661393884072013383964108521472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2029976655770578929039 : Int) * (-1166379802785 : Int) * (661393884072013383964108521472000 : Int) = (-473544754283168336691557065914723 : Int) * 1503835583371286211250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.hi) - (1 : Rat))) = N3.frac (-473544754283168336691557065914723) (661393884072013383964108521472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (1104705281591 : Int) * (10334279438625209124439195648 : Int) = (8906215264314956365655703125 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.hi) = N3.frac (8906215264314956365655703125) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (661393884072013383964108521472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (661393884072013383964108521472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-473544754283168336691557065914723 : Int) * 10334279438625209124439195648 + (8906215264314956365655703125 : Int) * 661393884072013383964108521472000) * (661393884072013383964108521472000 : Int) = (96453022632988870710407934085277 : Int) * 661393884072013383964108521472000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.hi)) = N3.frac (96453022632988870710407934085277) (661393884072013383964108521472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3306969420360066919820542607360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (160345026569 : Int) * 3306969420360066919820542607360000 ≤ (482265113143544813214725038994073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1530310119281305947502542898331648 rfl
  have hInt80 : (482265113143544813214725038994073 : Int) * 1099511627776 < ((160345026569 : Int)+1) * 3306969420360066919820542607360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1776659301078760972317999709028351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.lo))) = N3.frac (160345026569) 1099511627776 := root129_rdn_cert (160345026569 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (661393884072013383964108521472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((160345026577 : Int)-1) * 661393884072013383964108521472000 < (96453022632988870710407934085277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382113521339964005512321225981951 rfl
  have hInt84 : (96453022632988870710407934085277 : Int) * 1099511627776 ≤ (160345026577 : Int) * 661393884072013383964108521472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279280362732049378451787295490048 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.hi))) = N3.frac (160345026577) 1099511627776 := root129_rup_cert (160345026577 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P03.g.lo = N3.frac (160345026569) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (160345026569 : Int) * 1099511627776 = (160345026569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.lo))) = q11EdgeS004G026082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P03.g.hi = N3.frac (160345026577) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160345026577 : Int) * 1099511627776 = (160345026577 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P03AtanValue.hi))) = q11EdgeS004G026082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P03.l.lo = N3.frac (1032643452759) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1032643452759 : Int) * 2199023255552 = (1032643452759 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.lo) = q11EdgeS004G026082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P03.l.hi = N3.frac (1032643452767) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1032643452767 : Int) * 2199023255552 = (1032643452767 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P03LogValue.hi) = q11EdgeS004G026082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P03.a.lo = N3.frac (1104705281589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1104705281589 : Int) * 1099511627776 = (1104705281589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082P03AtanValue.lo = q11EdgeS004G026082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P03.a.hi = N3.frac (1104705281591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1104705281591 : Int) * 1099511627776 = (1104705281591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082P03AtanValue.hi = q11EdgeS004G026082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P03_exact : edge (q11EdgeS004G026082X - pinnedEdge 3) q11EdgeS004G026082Y = q11EdgeS004G026082P03 := by
  rw [q11EdgeS004G026082P03U_exact]
  exact q11EdgeS004G026082P03AtU_exact

end Li2Lean.P0.Q11Data
end
