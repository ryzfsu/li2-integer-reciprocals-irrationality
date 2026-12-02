/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082P03U : Rat := ((2069007457094017231911 : Rat) / 1453486252458698101250)
def q11EdgeS004G022082P03LogArgument : Rat := ((5614669678158974947785960210550206756711921 : Rat) / 2112622286086430272181161978090355251562500)
def q11EdgeS004G022082P03AtanArgument : Rat := ((689669152364672410637 : Rat) / 384978761412500000000)
theorem q11EdgeS004G022082P03U_exact : q11EdgeS004G022082X - pinnedEdge 3 = q11EdgeS004G022082P03U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (20 : Int) * 5813945009834792405000) * (1453486252458698101250 : Int) = (2069007457094017231911 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 3) = N3.frac (2069007457094017231911) (1453486252458698101250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P03U = N3.frac (2069007457094017231911) (1453486252458698101250) := rfl
  have hInt9 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2069007457094017231911 : Int) * 1453486252458698101250 = (2069007457094017231911 : Int) * 1453486252458698101250 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 3) = q11EdgeS004G022082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P03LogArgument_exact : q11EdgeS004G022082P03U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P03LogArgument := by
  have hBridge1 : q11EdgeS004G022082P03U = N3.frac (2069007457094017231911) (1453486252458698101250) := rfl
  have hInt2 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069007457094017231911 : Int) * (2069007457094017231911 : Int) * (2112622286086430272181161978090355251562500 : Int) = (4280791857510651556829553960550206756711921 : Int) * 1453486252458698101250 * 1453486252458698101250 := rfl
  have hBridge6 : (q11EdgeS004G022082P03U * q11EdgeS004G022082P03U) = N3.frac (4280791857510651556829553960550206756711921) (2112622286086430272181161978090355251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03U ^ 2) = (q11EdgeS004G022082P03U * q11EdgeS004G022082P03U) := pow_two q11EdgeS004G022082P03U
  have hBridge8 : (q11EdgeS004G022082P03U ^ 2) = N3.frac (4280791857510651556829553960550206756711921) (2112622286086430272181161978090355251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4280791857510651556829553960550206756711921 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 2112622286086430272181161978090355251562500) * (2112622286086430272181161978090355251562500 : Int) = (5614669678158974947785960210550206756711921 : Int) * 2112622286086430272181161978090355251562500 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P03U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (5614669678158974947785960210550206756711921) (2112622286086430272181161978090355251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P03LogArgument = N3.frac (5614669678158974947785960210550206756711921) (2112622286086430272181161978090355251562500) := rfl
  have hInt23 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5614669678158974947785960210550206756711921 : Int) * 2112622286086430272181161978090355251562500 = (5614669678158974947785960210550206756711921 : Int) * 2112622286086430272181161978090355251562500 := rfl
  have hBridge26 : ((q11EdgeS004G022082P03U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P03AtanArgument_exact : q11EdgeS004G022082P03U / q11EdgeS004G022082Y = q11EdgeS004G022082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P03U = N3.frac (2069007457094017231911) (1453486252458698101250) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384978761412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2069007457094017231911 : Int) * 1162789001966958481 * (384978761412500000000 : Int) = (689669152364672410637 : Int) * 1453486252458698101250 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P03U / q11EdgeS004G022082Y) = N3.frac (689669152364672410637) (384978761412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P03AtanArgument = N3.frac (689669152364672410637) (384978761412500000000) := rfl
  have hInt10 : (384978761412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384978761412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (689669152364672410637 : Int) * 384978761412500000000 = (689669152364672410637 : Int) * 384978761412500000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P03U / q11EdgeS004G022082Y) = q11EdgeS004G022082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P03LogK : Int := 1
def q11EdgeS004G022082P03LogDown : Rat := ((1461073907511 : Rat) / 1099511627776)
def q11EdgeS004G022082P03LogUp : Rat := ((182634238439 : Rat) / 137438953472)
def q11EdgeS004G022082P03LogY : Rat := ((361562279735 : Rat) / 2560585535287)
theorem q11EdgeS004G022082P03LogK_exact : logRed q11EdgeS004G022082P03LogArgument = q11EdgeS004G022082P03LogK := by
  have hBridge1 : q11EdgeS004G022082P03LogArgument = N3.frac (5614669678158974947785960210550206756711921) (2112622286086430272181161978090355251562500) := rfl
  have hInt2 : (2112622286086430272181161978090355251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (479325149919856555053818373676122634246481 : Int) * 5614669678158974947785960210550206756711921 + (-1273891884488016140404165857226160490570896 : Int) * 2112622286086430272181161978090355251562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P03LogArgument.num = (5614669678158974947785960210550206756711921 : Int) ∧ q11EdgeS004G022082P03LogArgument.den = (2112622286086430272181161978090355251562500 : Nat) := N3.canonical hInt2 (479325149919856555053818373676122634246481) (-1273891884488016140404165857226160490570896) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5614669678158974947785960210550206756711921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5614669678158974947785960210550206756711921 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5614669678158974947785960210550206756711921 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2112622286086430272181161978090355251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2112622286086430272181161978090355251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2112622286086430272181161978090355251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5614669678158974947785960210550206756711921 : Int) * 1 * (8450489144345721088724647912361421006250000 : Int) = (5614669678158974947785960210550206756711921 : Int) * 2112622286086430272181161978090355251562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P03LogArgument / pow2z (2 : Int)) = N3.frac (5614669678158974947785960210550206756711921) (8450489144345721088724647912361421006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8450489144345721088724647912361421006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8450489144345721088724647912361421006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5614669678158974947785960210550206756711921 : Int) * 3 ≤ (4 : Int) * 8450489144345721088724647912361421006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16957947542905959511540711017795063754864237 rfl
  have hBridge42 : (q11EdgeS004G022082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (8450489144345721088724647912361421006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8450489144345721088724647912361421006249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5614669678158974947785960210550206756711921 : Int) * 3 < (2 : Int) * 8450489144345721088724647912361421006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56969254214517334091415193072221742364236 rfl
  have hBridge46 : (q11EdgeS004G022082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5614669678158974947785960210550206756711921 : Int) - (Nat.log2 2112622286086430272181161978090355251562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G022082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G022082P03LogDown_exact : rdn (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK) = q11EdgeS004G022082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogArgument = N3.frac (5614669678158974947785960210550206756711921) (2112622286086430272181161978090355251562500) := rfl
  have hInt10 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4225244572172860544362323956180710503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5614669678158974947785960210550206756711921 : Int) * 1 * (4225244572172860544362323956180710503125000 : Int) = (5614669678158974947785960210550206756711921 : Int) * 2112622286086430272181161978090355251562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK) = N3.frac (5614669678158974947785960210550206756711921) (4225244572172860544362323956180710503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4225244572172860544362323956180710503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1461073907511 : Int) * 4225244572172860544362323956180710503125000 ≤ (5614669678158974947785960210550206756711921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2879768445806493915430485200555345742042696 rfl
  have hInt18 : (5614669678158974947785960210550206756711921 : Int) * 1099511627776 < ((1461073907511 : Int)+1) * 4225244572172860544362323956180710503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1345476126366366628931838755625364761082303 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK)) = N3.frac (1461073907511) 1099511627776 := root129_rdn_cert (1461073907511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P03LogDown = N3.frac (1461073907511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461073907511 : Int) * 1099511627776 = (1461073907511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK)) = q11EdgeS004G022082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P03LogUp_exact : rup (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK) = q11EdgeS004G022082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogArgument = N3.frac (5614669678158974947785960210550206756711921) (2112622286086430272181161978090355251562500) := rfl
  have hInt10 : (2112622286086430272181161978090355251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4225244572172860544362323956180710503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5614669678158974947785960210550206756711921 : Int) * 1 * (4225244572172860544362323956180710503125000 : Int) = (5614669678158974947785960210550206756711921 : Int) * 2112622286086430272181161978090355251562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK) = N3.frac (5614669678158974947785960210550206756711921) (4225244572172860544362323956180710503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4225244572172860544362323956180710503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1461073907512 : Int)-1) * 4225244572172860544362323956180710503125000 < (5614669678158974947785960210550206756711921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2879768445806493915430485200555345742042695 rfl
  have hInt18 : (5614669678158974947785960210550206756711921 : Int) * 1099511627776 ≤ (1461073907512 : Int) * 4225244572172860544362323956180710503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345476126366366628931838755625364761082304 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK)) = N3.frac (1461073907512) 1099511627776 := root129_rup_cert (1461073907512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P03LogUp = N3.frac (182634238439) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461073907512 : Int) * 137438953472 = (182634238439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P03LogArgument / pow2z q11EdgeS004G022082P03LogK)) = q11EdgeS004G022082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P03LogY_exact : logCoordinate q11EdgeS004G022082P03LogDown = q11EdgeS004G022082P03LogY := by
  have hBridge1 : q11EdgeS004G022082P03LogDown = N3.frac (1461073907511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1461073907511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (361562279735 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P03LogDown - (1 : Rat)) = N3.frac (361562279735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1461073907511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2560585535287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P03LogDown + (1 : Rat)) = N3.frac (2560585535287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361562279735 : Int) * 1099511627776 * (2560585535287 : Int) = (361562279735 : Int) * 1099511627776 * (2560585535287 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P03LogDown - (1 : Rat)) / (q11EdgeS004G022082P03LogDown + (1 : Rat))) = N3.frac (361562279735) (2560585535287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P03LogDown = ((q11EdgeS004G022082P03LogDown - (1 : Rat)) / (q11EdgeS004G022082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P03LogDown = N3.frac (361562279735) (2560585535287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt23 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361562279735 : Int) * 2560585535287 = (361562279735 : Int) * 2560585535287 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P03LogDown = q11EdgeS004G022082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P03LogH0 : Rat := ((8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332 : Rat) / 8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357)
def q11EdgeS004G022082P03LogH1 : Rat := ((432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791 : Rat) / 1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253)
def q11EdgeS004G022082P03LogH2 : Rat := ((198155665272545496279195313318056755155023635665026503668589843613112521769312 : Rat) / 976650026025331409899326872341561210710050474485691704088809079597635301752185)
def q11EdgeS004G022082P03LogH3 : Rat := ((4322984493367552984541718446530901735423425543836239 : Rat) / 29791363868669184762675513128823026811914703521007573)
def q11EdgeS004G022082P03LogH4 : Rat := ((73299126657875669068928084 : Rat) / 649103230068580219895064531)
def q11EdgeS004G022082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P03LogP1 : Rat := ((130727282127170391670225 : Rat) / 6556598283521012322172369)
def q11EdgeS004G022082P03LogP2 : Rat := ((17089622292356803324020217674458432065151550625 : Rat) / 42988981051470685083225848670740298429891347072161)
def q11EdgeS004G022082P03LogP3 : Rat := ((2234079874859708233172951460750900927266349041127814048103742392640625 : Rat) / 281861479372390017286963022320796886207806774743345369145399445771323319409)
def q11EdgeS004G022082P03LogP4 : Rat := ((292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625 : Rat) / 1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921)
def q11EdgeS004G022082P03LogP5 : Rat := ((38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625 : Rat) / 12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849)
def q11EdgeS004G022082P03LogP6 : Rat := ((4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625 : Rat) / 79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281)
theorem q11EdgeS004G022082P03LogH6_exact : hsum (q11EdgeS004G022082P03LogY ^ 2) 6 0 = q11EdgeS004G022082P03LogH6 := by
  have hBridge1 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt2 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge6 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge8 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P03LogH5_exact : hsum (q11EdgeS004G022082P03LogY ^ 2) 5 1 = q11EdgeS004G022082P03LogH5 := by
  have hBridge1 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt2 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge6 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge8 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130727282127170391670225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6556598283521012322172369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH6)) = q11EdgeS004G022082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 5 0 q11EdgeS004G022082P03LogH6 q11EdgeS004G022082P03LogH5 q11EdgeS004G022082P03LogH6_exact hBridge32
theorem q11EdgeS004G022082P03LogH4_exact : hsum (q11EdgeS004G022082P03LogY ^ 2) 4 2 = q11EdgeS004G022082P03LogH4 := by
  have hBridge1 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt2 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge6 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge8 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogH4 = N3.frac (73299126657875669068928084) (649103230068580219895064531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72122581118731135543896059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130727282127170391670225 : Int) * (1 : Int) * (72122581118731135543896059 : Int) = (130727282127170391670225 : Int) * 6556598283521012322172369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH5) = N3.frac (130727282127170391670225) (72122581118731135543896059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72122581118731135543896059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649103230068580219895064531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72122581118731135543896059 + (130727282127170391670225 : Int) * 9) * (649103230068580219895064531 : Int) = (73299126657875669068928084 : Int) * 9 * 72122581118731135543896059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH5)) = N3.frac (73299126657875669068928084) (649103230068580219895064531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649103230068580219895064531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649103230068580219895064531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73299126657875669068928084 : Int) * 649103230068580219895064531 = (73299126657875669068928084 : Int) * 649103230068580219895064531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH5)) = q11EdgeS004G022082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 4 1 q11EdgeS004G022082P03LogH5 q11EdgeS004G022082P03LogH4 q11EdgeS004G022082P03LogH5_exact hBridge32
theorem q11EdgeS004G022082P03LogH3_exact : hsum (q11EdgeS004G022082P03LogY ^ 2) 3 3 = q11EdgeS004G022082P03LogH3 := by
  have hBridge1 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt2 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge6 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge8 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogH3 = N3.frac (4322984493367552984541718446530901735423425543836239) (29791363868669184762675513128823026811914703521007573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P03LogH4 = N3.frac (73299126657875669068928084) (649103230068580219895064531) := rfl
  have hInt19 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649103230068580219895064531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4255909124095597823239359018403289544559243360143939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130727282127170391670225 : Int) * (73299126657875669068928084 : Int) * (4255909124095597823239359018403289544559243360143939 : Int) = (9582195610279308757479918303944598694883169098900 : Int) * 6556598283521012322172369 * 649103230068580219895064531 := rfl
  have hBridge23 : ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH4) = N3.frac (9582195610279308757479918303944598694883169098900) (4255909124095597823239359018403289544559243360143939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4255909124095597823239359018403289544559243360143939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29791363868669184762675513128823026811914703521007573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4255909124095597823239359018403289544559243360143939 + (9582195610279308757479918303944598694883169098900 : Int) * 7) * (29791363868669184762675513128823026811914703521007573 : Int) = (4322984493367552984541718446530901735423425543836239 : Int) * 7 * 4255909124095597823239359018403289544559243360143939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH4)) = N3.frac (4322984493367552984541718446530901735423425543836239) (29791363868669184762675513128823026811914703521007573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29791363868669184762675513128823026811914703521007573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29791363868669184762675513128823026811914703521007573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4322984493367552984541718446530901735423425543836239 : Int) * 29791363868669184762675513128823026811914703521007573 = (4322984493367552984541718446530901735423425543836239 : Int) * 29791363868669184762675513128823026811914703521007573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH4)) = q11EdgeS004G022082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 3 2 q11EdgeS004G022082P03LogH4 q11EdgeS004G022082P03LogH3 q11EdgeS004G022082P03LogH4_exact hBridge32
theorem q11EdgeS004G022082P03LogH2_exact : hsum (q11EdgeS004G022082P03LogY ^ 2) 2 4 = q11EdgeS004G022082P03LogH2 := by
  have hBridge1 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt2 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge6 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge8 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogH2 = N3.frac (198155665272545496279195313318056755155023635665026503668589843613112521769312) (976650026025331409899326872341561210710050474485691704088809079597635301752185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P03LogH3 = N3.frac (4322984493367552984541718446530901735423425543836239) (29791363868669184762675513128823026811914703521007573) := rfl
  have hInt19 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29791363868669184762675513128823026811914703521007573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195330005205066281979865374468312242142010094897138340817761815919527060350437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130727282127170391670225 : Int) * (4322984493367552984541718446530901735423425543836239 : Int) * (195330005205066281979865374468312242142010094897138340817761815919527060350437 : Int) = (565132013495842859865987769948902602602708153577632570165605538717092283775 : Int) * 6556598283521012322172369 * 29791363868669184762675513128823026811914703521007573 := rfl
  have hBridge23 : ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH3) = N3.frac (565132013495842859865987769948902602602708153577632570165605538717092283775) (195330005205066281979865374468312242142010094897138340817761815919527060350437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195330005205066281979865374468312242142010094897138340817761815919527060350437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (976650026025331409899326872341561210710050474485691704088809079597635301752185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195330005205066281979865374468312242142010094897138340817761815919527060350437 + (565132013495842859865987769948902602602708153577632570165605538717092283775 : Int) * 5) * (976650026025331409899326872341561210710050474485691704088809079597635301752185 : Int) = (198155665272545496279195313318056755155023635665026503668589843613112521769312 : Int) * 5 * 195330005205066281979865374468312242142010094897138340817761815919527060350437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH3)) = N3.frac (198155665272545496279195313318056755155023635665026503668589843613112521769312) (976650026025331409899326872341561210710050474485691704088809079597635301752185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (976650026025331409899326872341561210710050474485691704088809079597635301752185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (976650026025331409899326872341561210710050474485691704088809079597635301752185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198155665272545496279195313318056755155023635665026503668589843613112521769312 : Int) * 976650026025331409899326872341561210710050474485691704088809079597635301752185 = (198155665272545496279195313318056755155023635665026503668589843613112521769312 : Int) * 976650026025331409899326872341561210710050474485691704088809079597635301752185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH3)) = q11EdgeS004G022082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 2 3 q11EdgeS004G022082P03LogH3 q11EdgeS004G022082P03LogH2 q11EdgeS004G022082P03LogH3_exact hBridge32
theorem q11EdgeS004G022082P03LogH1_exact : hsum (q11EdgeS004G022082P03LogY ^ 2) 1 5 = q11EdgeS004G022082P03LogH1 := by
  have hBridge1 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt2 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge6 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge8 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogH1 = N3.frac (432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791) (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P03LogH2 = N3.frac (198155665272545496279195313318056755155023635665026503668589843613112521769312) (976650026025331409899326872341561210710050474485691704088809079597635301752185) := rfl
  have hInt19 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (976650026025331409899326872341561210710050474485691704088809079597635301752185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130727282127170391670225 : Int) * (198155665272545496279195313318056755155023635665026503668589843613112521769312 : Int) * (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) = (5180870311836239102860785908322815905380838463619477473619292147767430556651397765196351748765827040 : Int) * 6556598283521012322172369 * 976650026025331409899326872341561210710050474485691704088809079597635301752185 := rfl
  have hBridge23 : ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH2) = N3.frac (5180870311836239102860785908322815905380838463619477473619292147767430556651397765196351748765827040) (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 + (5180870311836239102860785908322815905380838463619477473619292147767430556651397765196351748765827040 : Int) * 3) * (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) = (432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791 : Int) * 3 * 1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH2)) = N3.frac (432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791) (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791 : Int) * 1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 = (432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791 : Int) * 1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH2)) = q11EdgeS004G022082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 1 4 q11EdgeS004G022082P03LogH2 q11EdgeS004G022082P03LogH1 q11EdgeS004G022082P03LogH2_exact hBridge32
theorem q11EdgeS004G022082P03LogH0_exact : hsum (q11EdgeS004G022082P03LogY ^ 2) 0 6 = q11EdgeS004G022082P03LogH0 := by
  have hBridge1 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt2 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge6 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge8 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P03LogH0 = N3.frac (8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332) (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P03LogH1 = N3.frac (432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791) (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253) := rfl
  have hInt19 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130727282127170391670225 : Int) * (432080995927732234746931339980161672803349479064422061865212783585416594319750983699502776732185318791 : Int) * (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) = (56484774256433412957642893447959850994848347406027675565368889952153301613485733091929251301306926318467913872440022567697975 : Int) * 6556598283521012322172369 * 1280700376847687986932211662215516570693905921802407753174780474312947491289298757802919274950258475253 := rfl
  have hBridge23 : ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH1) = N3.frac (56484774256433412957642893447959850994848347406027675565368889952153301613485733091929251301306926318467913872440022567697975) (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 + (56484774256433412957642893447959850994848347406027675565368889952153301613485733091929251301306926318467913872440022567697975 : Int) * 1) * (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) = (8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332 : Int) * 1 * 8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH1)) = N3.frac (8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332) (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332 : Int) * 8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 = (8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332 : Int) * 8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P03LogY ^ 2) * q11EdgeS004G022082P03LogH1)) = q11EdgeS004G022082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 0 5 q11EdgeS004G022082P03LogH1 q11EdgeS004G022082P03LogH0 q11EdgeS004G022082P03LogH1_exact hBridge32
theorem q11EdgeS004G022082P03LogP0_exact : (q11EdgeS004G022082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P03LogP0 := by
  have hBridge1 : q11EdgeS004G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P03LogP1_exact : (q11EdgeS004G022082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P03LogP1 := by
  have hBridge1 : q11EdgeS004G022082P03LogP1 = N3.frac (130727282127170391670225) (6556598283521012322172369) := rfl
  have hBridge2 : q11EdgeS004G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt4 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge8 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge10 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130727282127170391670225 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 1 * 6556598283521012322172369 := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogP0 * (q11EdgeS004G022082P03LogY ^ 2)) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130727282127170391670225 : Int) * 6556598283521012322172369 = (130727282127170391670225 : Int) * 6556598283521012322172369 := rfl
  have hBridge19 : (q11EdgeS004G022082P03LogP0 * (q11EdgeS004G022082P03LogY ^ 2)) = q11EdgeS004G022082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 0 q11EdgeS004G022082P03LogP0 q11EdgeS004G022082P03LogP1 q11EdgeS004G022082P03LogP0_exact hBridge19
theorem q11EdgeS004G022082P03LogP2_exact : (q11EdgeS004G022082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P03LogP2 := by
  have hBridge1 : q11EdgeS004G022082P03LogP2 = N3.frac (17089622292356803324020217674458432065151550625) (42988981051470685083225848670740298429891347072161) := rfl
  have hBridge2 : q11EdgeS004G022082P03LogP1 = N3.frac (130727282127170391670225) (6556598283521012322172369) := rfl
  have hBridge3 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt4 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge8 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge10 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge9.trans hBridge8
  have hInt11 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42988981051470685083225848670740298429891347072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130727282127170391670225 : Int) * (130727282127170391670225 : Int) * (42988981051470685083225848670740298429891347072161 : Int) = (17089622292356803324020217674458432065151550625 : Int) * 6556598283521012322172369 * 6556598283521012322172369 := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogP1 * (q11EdgeS004G022082P03LogY ^ 2)) = N3.frac (17089622292356803324020217674458432065151550625) (42988981051470685083225848670740298429891347072161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42988981051470685083225848670740298429891347072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42988981051470685083225848670740298429891347072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17089622292356803324020217674458432065151550625 : Int) * 42988981051470685083225848670740298429891347072161 = (17089622292356803324020217674458432065151550625 : Int) * 42988981051470685083225848670740298429891347072161 := rfl
  have hBridge19 : (q11EdgeS004G022082P03LogP1 * (q11EdgeS004G022082P03LogY ^ 2)) = q11EdgeS004G022082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 1 q11EdgeS004G022082P03LogP1 q11EdgeS004G022082P03LogP2 q11EdgeS004G022082P03LogP1_exact hBridge19
theorem q11EdgeS004G022082P03LogP3_exact : (q11EdgeS004G022082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P03LogP3 := by
  have hBridge1 : q11EdgeS004G022082P03LogP3 = N3.frac (2234079874859708233172951460750900927266349041127814048103742392640625) (281861479372390017286963022320796886207806774743345369145399445771323319409) := rfl
  have hBridge2 : q11EdgeS004G022082P03LogP2 = N3.frac (17089622292356803324020217674458432065151550625) (42988981051470685083225848670740298429891347072161) := rfl
  have hBridge3 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt4 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge8 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge10 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge9.trans hBridge8
  have hInt11 : (42988981051470685083225848670740298429891347072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (281861479372390017286963022320796886207806774743345369145399445771323319409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17089622292356803324020217674458432065151550625 : Int) * (130727282127170391670225 : Int) * (281861479372390017286963022320796886207806774743345369145399445771323319409 : Int) = (2234079874859708233172951460750900927266349041127814048103742392640625 : Int) * 42988981051470685083225848670740298429891347072161 * 6556598283521012322172369 := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogP2 * (q11EdgeS004G022082P03LogY ^ 2)) = N3.frac (2234079874859708233172951460750900927266349041127814048103742392640625) (281861479372390017286963022320796886207806774743345369145399445771323319409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (281861479372390017286963022320796886207806774743345369145399445771323319409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281861479372390017286963022320796886207806774743345369145399445771323319409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2234079874859708233172951460750900927266349041127814048103742392640625 : Int) * 281861479372390017286963022320796886207806774743345369145399445771323319409 = (2234079874859708233172951460750900927266349041127814048103742392640625 : Int) * 281861479372390017286963022320796886207806774743345369145399445771323319409 := rfl
  have hBridge19 : (q11EdgeS004G022082P03LogP2 * (q11EdgeS004G022082P03LogY ^ 2)) = q11EdgeS004G022082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 2 q11EdgeS004G022082P03LogP2 q11EdgeS004G022082P03LogP3 q11EdgeS004G022082P03LogP2_exact hBridge19
theorem q11EdgeS004G022082P03LogP4_exact : (q11EdgeS004G022082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P03LogP4 := by
  have hBridge1 : q11EdgeS004G022082P03LogP4 = N3.frac (292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625) (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921) := rfl
  have hBridge2 : q11EdgeS004G022082P03LogP3 = N3.frac (2234079874859708233172951460750900927266349041127814048103742392640625) (281861479372390017286963022320796886207806774743345369145399445771323319409) := rfl
  have hBridge3 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt4 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge8 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge10 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge9.trans hBridge8
  have hInt11 : (281861479372390017286963022320796886207806774743345369145399445771323319409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2234079874859708233172951460750900927266349041127814048103742392640625 : Int) * (130727282127170391670225 : Int) * (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 : Int) = (292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625 : Int) * 281861479372390017286963022320796886207806774743345369145399445771323319409 * 6556598283521012322172369 := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogP3 * (q11EdgeS004G022082P03LogY ^ 2)) = N3.frac (292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625) (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625 : Int) * 1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 = (292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625 : Int) * 1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 := rfl
  have hBridge19 : (q11EdgeS004G022082P03LogP3 * (q11EdgeS004G022082P03LogY ^ 2)) = q11EdgeS004G022082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 3 q11EdgeS004G022082P03LogP3 q11EdgeS004G022082P03LogP4 q11EdgeS004G022082P03LogP3_exact hBridge19
theorem q11EdgeS004G022082P03LogP5_exact : (q11EdgeS004G022082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P03LogP5 := by
  have hBridge1 : q11EdgeS004G022082P03LogP5 = N3.frac (38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625) (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849) := rfl
  have hBridge2 : q11EdgeS004G022082P03LogP4 = N3.frac (292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625) (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921) := rfl
  have hBridge3 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt4 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge8 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge10 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge9.trans hBridge8
  have hInt11 : (1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292055190095418601344198530668266315738864117514442087789807476580620608056964548841937890625 : Int) * (130727282127170391670225 : Int) * (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 : Int) = (38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625 : Int) * 1848052491843705608848790277367267778779085024245898633729841954275537505467963575473187986941209921 * 6556598283521012322172369 := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogP4 * (q11EdgeS004G022082P03LogY ^ 2)) = N3.frac (38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625) (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625 : Int) * 12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 = (38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625 : Int) * 12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 := rfl
  have hBridge19 : (q11EdgeS004G022082P03LogP4 * (q11EdgeS004G022082P03LogY ^ 2)) = q11EdgeS004G022082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 4 q11EdgeS004G022082P03LogP4 q11EdgeS004G022082P03LogP5 q11EdgeS004G022082P03LogP4_exact hBridge19
theorem q11EdgeS004G022082P03LogP6_exact : (q11EdgeS004G022082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P03LogP6 := by
  have hBridge1 : q11EdgeS004G022082P03LogP6 = N3.frac (4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625) (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281) := rfl
  have hBridge2 : q11EdgeS004G022082P03LogP5 = N3.frac (38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625) (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849) := rfl
  have hBridge3 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hInt4 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge8 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge10 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge9.trans hBridge8
  have hInt11 : (12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38179581232308167319725021005972883921319906731771205069428670328866276864878858380971167038566434746084307119140625 : Int) * (130727282127170391670225 : Int) * (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 : Int) = (4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625 : Int) * 12116937795879169819607370019530661340137974069818664344983281695944807496140847841792516791063678725330649041550715974872849 * 6556598283521012322172369 := rfl
  have hBridge15 : (q11EdgeS004G022082P03LogP5 * (q11EdgeS004G022082P03LogY ^ 2)) = N3.frac (4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625) (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625 : Int) * 79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 = (4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625 : Int) * 79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 := rfl
  have hBridge19 : (q11EdgeS004G022082P03LogP5 * (q11EdgeS004G022082P03LogY ^ 2)) = q11EdgeS004G022082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03LogY ^ 2) 5 q11EdgeS004G022082P03LogP5 q11EdgeS004G022082P03LogP6 q11EdgeS004G022082P03LogP5_exact hBridge19
def q11EdgeS004G022082P03LogPositive : QI := ⟨((1074720710949 : Rat) / 1099511627776), ((1074720710991 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P03LogPositive_exact : logPos q11EdgeS004G022082P03LogArgument q11EdgeS004G022082P03LogK = q11EdgeS004G022082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P03LogArgument q11EdgeS004G022082P03LogK q11EdgeS004G022082P03LogDown q11EdgeS004G022082P03LogUp q11EdgeS004G022082P03LogY q11EdgeS004G022082P03LogH0 q11EdgeS004G022082P03LogP6 q11EdgeS004G022082P03LogPositive
    q11EdgeS004G022082P03LogDown_exact q11EdgeS004G022082P03LogUp_exact q11EdgeS004G022082P03LogY_exact q11EdgeS004G022082P03LogH0_exact q11EdgeS004G022082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P03LogDown = N3.frac (1461073907511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082P03LogUp = N3.frac (182634238439) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G022082P03LogY = N3.frac (361562279735) (2560585535287) := rfl
  have hBridge7 : q11EdgeS004G022082P03LogH0 = N3.frac (8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332) (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357) := rfl
  have hBridge8 : q11EdgeS004G022082P03LogP6 = N3.frac (4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625) (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1461073907511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1461073907510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2560585535287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2560585535286 rfl
  have hInt15 : (0 : Int) * 2560585535287 ≤ (361562279735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361562279735 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G022082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361562279735 : Int) * (8453522666800698097945550316982708159710464377790362066638783105241904896439093287454143387508436282972607699667086193154582332 : Int) * (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 : Int) = (3056474927199957203182671492507419848799101977969391610724984408297465563010577652588255757459125744016565602449445884541713339219672642020 : Int) * 2560585535287 * 8397037892544264684987907423534748308715616030384334391073414215289751594825607554362214136207129356654139785794646170586884357 := rfl
  have hBridge21 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0) = N3.frac (3056474927199957203182671492507419848799101977969391610724984408297465563010577652588255757459125744016565602449445884541713339219672642020) (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3056474927199957203182671492507419848799101977969391610724984408297465563010577652588255757459125744016565602449445884541713339219672642020 : Int) * (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 : Int) = (6112949854399914406365342985014839697598203955938783221449968816594931126021155305176511514918251488033131204898891769083426678439345284040 : Int) * 1 * 21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) = N3.frac (6112949854399914406365342985014839697598203955938783221449968816594931126021155305176511514918251488033131204898891769083426678439345284040) (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (203428005872303250924307476185687363337501160354454277211714727102938264703228103106287086893392993731718330501475249906852422659182191105770943835411541613698647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361562279735 : Int) * (4991112887253169599226678285470335256411140446937994585920542125488516585994948002192580187024942321193167627097219865030801604160400390625 : Int) * (203428005872303250924307476185687363337501160354454277211714727102938264703228103106287086893392993731718330501475249906852422659182191105770943835411541613698647 : Int) = (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375 : Int) * 2560585535287 * 79445893553992243213352254754284264213427877747188975000700959313095974894027337505716730930940095291344572542412396931383924552192319074118236109281 := rfl
  have hBridge31 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) = N3.frac (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375) (203428005872303250924307476185687363337501160354454277211714727102938264703228103106287086893392993731718330501475249906852422659182191105770943835411541613698647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2560585535287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (361562279735 : Int) * (361562279735 : Int) * (6556598283521012322172369 : Int) = (130727282127170391670225 : Int) * 2560585535287 * 2560585535287 := rfl
  have hBridge36 : (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) = N3.frac (130727282127170391670225) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G022082P03LogY ^ 2) = (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogY) := pow_two q11EdgeS004G022082P03LogY
  have hBridge38 : (q11EdgeS004G022082P03LogY ^ 2) = N3.frac (130727282127170391670225) (6556598283521012322172369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6556598283521012322172369 - (130727282127170391670225 : Int) * 1) * (6556598283521012322172369 : Int) = (6425871001393841930502144 : Int) * 1 * 6556598283521012322172369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2)) = N3.frac (6425871001393841930502144) (6556598283521012322172369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (203428005872303250924307476185687363337501160354454277211714727102938264703228103106287086893392993731718330501475249906852422659182191105770943835411541613698647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6556598283521012322172369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199372001650864962438207794003142305417729768501378371264198812558925715882565044350974661963056543910779091735026967826495294994869147189457490980549549958889472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6425871001393841930502144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375 : Int) * 6556598283521012322172369 * (199372001650864962438207794003142305417729768501378371264198812558925715882565044350974661963056543910779091735026967826495294994869147189457490980549549958889472 : Int) = (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375 : Int) * 203428005872303250924307476185687363337501160354454277211714727102938264703228103106287086893392993731718330501475249906852422659182191105770943835411541613698647 * (6425871001393841930502144 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))) = N3.frac (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375) (199372001650864962438207794003142305417729768501378371264198812558925715882565044350974661963056543910779091735026967826495294994869147189457490980549549958889472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (199372001650864962438207794003142305417729768501378371264198812558925715882565044350974661963056543910779091735026967826495294994869147189457490980549549958889472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375 : Int) * (99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 : Int) = (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375 : Int) * 1 * 199372001650864962438207794003142305417729768501378371264198812558925715882565044350974661963056543910779091735026967826495294994869147189457490980549549958889472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2)))) = N3.frac (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375) (99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G022082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G022082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G022082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((182634238439 : Int) * 1099511627776 - (1461073907511 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G022082P03LogUp - q11EdgeS004G022082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1461073907511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1461073907511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1461073907511 : Int) = (1 : Int) * 1099511627776 * (1461073907511 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G022082P03LogUp - q11EdgeS004G022082P03LogDown) / q11EdgeS004G022082P03LogDown) = N3.frac (1) (1461073907511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6112949854399914406365342985014839697598203955938783221449968816594931126021155305176511514918251488033131204898891769083426678439345284040 : Int) * 99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 - (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375 : Int) * 21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459) * (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 : Int) = (727426429627073058724405147353766291468120218183647246617956382331910560422058421280187236030173436695254644193488061099835992949216000591976268156298549976511815 : Int) * 21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 * 99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) = N3.frac (727426429627073058724405147353766291468120218183647246617956382331910560422058421280187236030173436695254644193488061099835992949216000591976268156298549976511815) (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G022082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((727426429627073058724405147353766291468120218183647246617956382331910560422058421280187236030173436695254644193488061099835992949216000591976268156298549976511815 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224) * (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 : Int) = (1192530586038665275202419844846875619739367607072911731444781258958140179491408463383162148355949545124212728191751379829266396432852938798257660568162747261006557983302730497779 : Int) * 2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) + ((q11EdgeS004G022082P03LogK : Rat) * L2.lo)) = N3.frac (1192530586038665275202419844846875619739367607072911731444781258958140179491408463383162148355949545124212728191751379829266396432852938798257660568162747261006557983302730497779) (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7675822063558301053871000069120978758582596087303067293671654283518640061478754207512524485577676940564995031798538261320068857302462166794113402751157673417244672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6112949854399914406365342985014839697598203955938783221449968816594931126021155305176511514918251488033131204898891769083426678439345284040 : Int) * 99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 + (1804598153929994022400994093926075542022757714446168122674518544458730507395692572865533070922530812957484292559271174881065633994729425844759521484375 : Int) * 21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459) * (7675822063558301053871000069120978758582596087303067293671654283518640061478754207512524485577676940564995031798538261320068857302462166794113402751157673417244672 : Int) = (2182279289159127291878434521511051964868976288022446427878579037887607537112819761979498364311812403007833677775916764353635739779332109411117136048988616238129195 : Int) * 21501333766905678374751571363213724519717393600617628933105921532972383647241790259001561035846450651613892458733507583370981996210411805459 * 99686000825432481219103897001571152708864884250689185632099406279462857941282522175487330981528271955389545867513483913247647497434573594728745490274774979444736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) = N3.frac (2182279289159127291878434521511051964868976288022446427878579037887607537112819761979498364311812403007833677775916764353635739779332109411117136048988616238129195) (7675822063558301053871000069120978758582596087303067293671654283518640061478754207512524485577676940564995031798538261320068857302462166794113402751157673417244672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7675822063558301053871000069120978758582596087303067293671654283518640061478754207512524485577676940564995031798538261320068857302462166794113402751157673417244672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1461073907511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2182279289159127291878434521511051964868976288022446427878579037887607537112819761979498364311812403007833677775916764353635739779332109411117136048988616238129195 : Int) * 1461073907511 + (1 : Int) * 7675822063558301053871000069120978758582596087303067293671654283518640061478754207512524485577676940564995031798538261320068857302462166794113402751157673417244672) * (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 : Int) = (727426429721460279995730435776904775131820314494390151162883025579365538000580142496842683258035777818244451676560998990379134728694871169923260145782835941067449 : Int) * 7675822063558301053871000069120978758582596087303067293671654283518640061478754207512524485577676940564995031798538261320068857302462166794113402751157673417244672 * 1461073907511 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) + ((q11EdgeS004G022082P03LogUp - q11EdgeS004G022082P03LogDown) / q11EdgeS004G022082P03LogDown)) = N3.frac (727426429721460279995730435776904775131820314494390151162883025579365538000580142496842683258035777818244451676560998990379134728694871169923260145782835941067449) (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G022082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((727426429721460279995730435776904775131820314494390151162883025579365538000580142496842683258035777818244451676560998990379134728694871169923260145782835941067449 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224) * (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 : Int) = (1192530586083672609565348185652719887273777970747290077632589379340714260916953967942597195147195606064078149953390734950274064668987014915957767638093033678087280697210474217741 : Int) * 2558607354519433684623666689706992919527532029101022431223884761172880020492918069170841495192558980188331677266179420440022952434154055598037800917052557805748224 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) + ((q11EdgeS004G022082P03LogUp - q11EdgeS004G022082P03LogDown) / q11EdgeS004G022082P03LogDown)) + ((q11EdgeS004G022082P03LogK : Rat) * L2.hi)) = N3.frac (1192530586083672609565348185652719887273777970747290077632589379340714260916953967942597195147195606064078149953390734950274064668987014915957767638093033678087280697210474217741) (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1074720710949 : Int) * 1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 ≤ (1192530586038665275202419844846875619739367607072911731444781258958140179491408463383162148355949545124212728191751379829266396432852938798257660568162747261006557983302730497779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1096746708122993618534426167288073248800162570237211620845530892631131011061774269411639727483220498197799669800019319807744801467645815589713976153603617744113038198427042709504 rfl
  have hInt114 : (1192530586038665275202419844846875619739367607072911731444781258958140179491408463383162148355949545124212728191751379829266396432852938798257660568162747261006557983302730497779 : Int) * 1099511627776 < ((1074720710949 : Int)+1) * 1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123292351763668714297751323760259404020201442052323153564661959948405436698291795981255730353197167373571254799713756497655547402705048629015901755604945967886961801572957290495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) + ((q11EdgeS004G022082P03LogK : Rat) * L2.lo))) = N3.frac (1074720710949) 1099511627776 := root129_rdn_cert (1074720710949 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1074720710991 : Int)-1) * 1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 < (1192530586083672609565348185652719887273777970747290077632589379340714260916953967942597195147195606064078149953390734950274064668987014915957767638093033678087280697210474217741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561232720011877921891863205024403539145113908210036517422616069979640919802723624688608087529618541288452584573025946976279271337591672490324063162380786711312689625287167574015 rfl
  have hInt118 : (1192530586083672609565348185652719887273777970747290077632589379340714260916953967942597195147195606064078149953390734950274064668987014915957767638093033678087280697210474217741 : Int) * 1099511627776 ≤ (1074720710991 : Int) * 1220039059886662332832177491048332652820364012289534774410192852579536447760066065392895457836417665571370924599733076305400348870350864218729877909208563712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658806339874784410940314286023929113675250104079498256987576782599895527957342440704287370306799124282918340026707129329121077532759191728405814746827777000687310374712832425984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) + ((q11EdgeS004G022082P03LogUp - q11EdgeS004G022082P03LogDown) / q11EdgeS004G022082P03LogDown)) + ((q11EdgeS004G022082P03LogK : Rat) * L2.hi))) = N3.frac (1074720710991) 1099511627776 := root129_rup_cert (1074720710991 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G022082P03LogPositive.lo = N3.frac (1074720710949) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G022082P03LogPositive.hi = N3.frac (1074720710991) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1074720710949 : Int) * 1099511627776 = (1074720710949 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) + ((q11EdgeS004G022082P03LogK : Rat) * L2.lo))) = q11EdgeS004G022082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1074720710991 : Int) * 1099511627776 = (1074720710991 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P03LogY * q11EdgeS004G022082P03LogP6) / ((1 : Rat) - (q11EdgeS004G022082P03LogY ^ 2))))) + ((q11EdgeS004G022082P03LogUp - q11EdgeS004G022082P03LogDown) / q11EdgeS004G022082P03LogDown)) + ((q11EdgeS004G022082P03LogK : Rat) * L2.hi))) = q11EdgeS004G022082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G022082P03LogValue : QI := ⟨((1074720710949 : Rat) / 1099511627776), ((1074720710991 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P03LogValue_exact : logI q11EdgeS004G022082P03LogArgument = q11EdgeS004G022082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P03LogArgument q11EdgeS004G022082P03LogK q11EdgeS004G022082P03LogPositive q11EdgeS004G022082P03LogValue q11EdgeS004G022082P03LogK_exact q11EdgeS004G022082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P03LogArgument = N3.frac (5614669678158974947785960210550206756711921) (2112622286086430272181161978090355251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2112622286086430272181161978090355251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112622286086430272181161978090355251562499 rfl
  have hInt7 : (0 : Int) * 2112622286086430272181161978090355251562500 < (5614669678158974947785960210550206756711921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5614669678158974947785960210550206756711920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P03LogPositive.lo = N3.frac (1074720710949) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082P03LogPositive.hi = N3.frac (1074720710991) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G022082P03LogValue.lo = N3.frac (1074720710949) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082P03LogValue.hi = N3.frac (1074720710991) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1074720710949 : Int) * 1099511627776 = (1074720710949 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082P03LogPositive.lo = q11EdgeS004G022082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1074720710991 : Int) * 1099511627776 = (1074720710991 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G022082P03LogPositive.hi = q11EdgeS004G022082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P03AtanMagnitude : Rat := ((689669152364672410637 : Rat) / 384978761412500000000)
def q11EdgeS004G022082P03AtanReduced : Rat := ((384978761412500000000 : Rat) / 689669152364672410637)
def q11EdgeS004G022082P03AtanRatio : Rat := ((80288370460327589363 : Rat) / 1764317066141844821274)
def q11EdgeS004G022082P03AtanDown : Rat := ((50035222461 : Rat) / 1099511627776)
def q11EdgeS004G022082P03AtanUp : Rat := ((25017611231 : Rat) / 549755813888)
def q11EdgeS004G022082P03AtanIndex : Nat := 2
theorem q11EdgeS004G022082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P03AtanArgument = q11EdgeS004G022082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P03AtanArgument = N3.frac (689669152364672410637) (384978761412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384978761412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384978761412499999999 rfl
  have hInt5 : (0 : Int) * 384978761412500000000 ≤ (689669152364672410637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689669152364672410637 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P03AtanMagnitude = N3.frac (689669152364672410637) (384978761412500000000) := rfl
  have hInt8 : (384978761412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384978761412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (689669152364672410637 : Int) * 384978761412500000000 = (689669152364672410637 : Int) * 384978761412500000000 := rfl
  have hBridge11 : q11EdgeS004G022082P03AtanArgument = q11EdgeS004G022082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P03AtanMagnitude = q11EdgeS004G022082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P03AtanMagnitude = N3.frac (689669152364672410637) (384978761412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384978761412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384978761412499999999 rfl
  have hInt5 : (1 : Int) * 384978761412500000000 < (689669152364672410637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304690390952172410636 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384978761412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384978761412500000000 * (689669152364672410637 : Int) = (384978761412500000000 : Int) * 1 * (689669152364672410637 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P03AtanMagnitude) = N3.frac (384978761412500000000) (689669152364672410637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P03AtanReduced = N3.frac (384978761412500000000) (689669152364672410637) := rfl
  have hInt14 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384978761412500000000 : Int) * 689669152364672410637 = (384978761412500000000 : Int) * 689669152364672410637 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P03AtanMagnitude) = q11EdgeS004G022082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P03AtanIndex_exact : atIdx q11EdgeS004G022082P03AtanReduced = q11EdgeS004G022082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P03AtanReduced = N3.frac (384978761412500000000) (689669152364672410637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (689669152364672410637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689669152364672410636 rfl
  have hInt12 : (1 : Int) * 689669152364672410637 ≤ (384978761412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2390160938935327589363 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (689669152364672410637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689669152364672410636 rfl
  have hInt24 : (3 : Int) * 689669152364672410637 ≤ (384978761412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1010822634205982768089 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (689669152364672410637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689669152364672410636 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (384978761412500000000 : Int) * 8 < (5 : Int) * 689669152364672410637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368515670523362053184 rfl
  have hBridge37 : q11EdgeS004G022082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G022082P03AtanIndex]
theorem q11EdgeS004G022082P03AtanRatio_exact : (q11EdgeS004G022082P03AtanReduced - (q11EdgeS004G022082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P03AtanReduced * ((q11EdgeS004G022082P03AtanIndex : Rat) / 4)) = q11EdgeS004G022082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P03AtanReduced = N3.frac (384978761412500000000) (689669152364672410637) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G022082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1379338304729344821274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384978761412500000000 : Int) * 2 - (1 : Int) * 689669152364672410637) * (1379338304729344821274 : Int) = (80288370460327589363 : Int) * 689669152364672410637 * 2 := rfl
  have hBridge16 : (q11EdgeS004G022082P03AtanReduced - ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (80288370460327589363) (1379338304729344821274) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384978761412500000000 : Int) * (1 : Int) * (689669152364672410637 : Int) = (192489380706250000000 : Int) * 689669152364672410637 * 2 := rfl
  have hBridge22 : (q11EdgeS004G022082P03AtanReduced * ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (192489380706250000000) (689669152364672410637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 689669152364672410637 + (192489380706250000000 : Int) * 1) * (689669152364672410637 : Int) = (882158533070922410637 : Int) * 1 * 689669152364672410637 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P03AtanReduced * ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (882158533070922410637) (689669152364672410637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1379338304729344821274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (689669152364672410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1764317066141844821274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (882158533070922410637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (80288370460327589363 : Int) * 689669152364672410637 * (1764317066141844821274 : Int) = (80288370460327589363 : Int) * 1379338304729344821274 * (882158533070922410637 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P03AtanReduced - ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P03AtanReduced * ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (80288370460327589363) (1764317066141844821274) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P03AtanRatio = N3.frac (80288370460327589363) (1764317066141844821274) := rfl
  have hInt35 : (1764317066141844821274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1764317066141844821274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (80288370460327589363 : Int) * 1764317066141844821274 = (80288370460327589363 : Int) * 1764317066141844821274 := rfl
  have hBridge38 : ((q11EdgeS004G022082P03AtanReduced - ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P03AtanReduced * ((q11EdgeS004G022082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P03AtanDown_exact : rdn q11EdgeS004G022082P03AtanRatio = q11EdgeS004G022082P03AtanDown := by
  have hBridge1 : q11EdgeS004G022082P03AtanRatio = N3.frac (80288370460327589363) (1764317066141844821274) := rfl
  have hInt2 : 0 < (1764317066141844821274 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50035222461 : Int) * 1764317066141844821274 ≤ (80288370460327589363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171245597328857511374 rfl
  have hInt4 : (80288370460327589363 : Int) * 1099511627776 < ((50035222461 : Int)+1) * 1764317066141844821274 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1593071468812987309899 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P03AtanRatio) = N3.frac (50035222461) 1099511627776 := root129_rdn_cert (50035222461 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50035222461 : Int) * 1099511627776 = (50035222461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P03AtanRatio) = q11EdgeS004G022082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P03AtanUp_exact : rup q11EdgeS004G022082P03AtanRatio = q11EdgeS004G022082P03AtanUp := by
  have hBridge1 : q11EdgeS004G022082P03AtanRatio = N3.frac (80288370460327589363) (1764317066141844821274) := rfl
  have hInt2 : 0 < (1764317066141844821274 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50035222462 : Int)-1) * 1764317066141844821274 < (80288370460327589363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171245597328857511373 rfl
  have hInt4 : (80288370460327589363 : Int) * 1099511627776 ≤ (50035222462 : Int) * 1764317066141844821274 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1593071468812987309900 rfl
  have hBridge5 : (rup q11EdgeS004G022082P03AtanRatio) = N3.frac (50035222462) 1099511627776 := root129_rup_cert (50035222462 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P03AtanUp = N3.frac (25017611231) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50035222462 : Int) * 549755813888 = (25017611231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P03AtanRatio) = q11EdgeS004G022082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P03AtanH0 : Rat := ((141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G022082P03AtanH1 : Rat := ((117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G022082P03AtanH2 : Rat := ((19406615409729165167315404772991656198381770837506942512800248577608627011 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G022082P03AtanH3 : Rat := ((16050667860482267917421114050479941045630737268535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G022082P03AtanH4 : Rat := ((13275652304380425091699247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G022082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P03AtanP1 : Rat := ((2503523486721758896521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G022082P03AtanP2 : Rat := ((6267629848567472893860470289119211585903441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G022082P03AtanP3 : Rat := ((15691158531967009448752214144301468050729359058978511975016828761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G022082P03AtanP4 : Rat := ((39283183918653923199303664548067896910426105674534322942412801808942511492944175640481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G022082P03AtanP5 : Rat := ((98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G022082P03AtanP6 : Rat := ((246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G022082P03AtanH6_exact : hsum (-q11EdgeS004G022082P03AtanDown ^ 2) 6 0 = q11EdgeS004G022082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge8 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (-2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P03AtanH5_exact : hsum (-q11EdgeS004G022082P03AtanDown ^ 2) 5 1 = q11EdgeS004G022082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge8 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (-2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2503523486721758896521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH6)) = q11EdgeS004G022082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P03AtanDown ^ 2) 5 0 q11EdgeS004G022082P03AtanH6 q11EdgeS004G022082P03AtanH5 q11EdgeS004G022082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c56e1bf34052c48 : q11EdgeS004G022082P03AtanH4 = N3.frac (13275652304380425091699247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanH4_exact : hsum (-q11EdgeS004G022082P03AtanDown ^ 2) 4 2 = q11EdgeS004G022082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge8 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (-2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P03AtanH4 = N3.frac (13275652304380425091699247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c56e1bf34052c48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2503523486721758896521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2503523486721758896521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH5) = N3.frac (-2503523486721758896521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2503523486721758896521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275652304380425091699247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH5)) = N3.frac (13275652304380425091699247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275652304380425091699247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275652304380425091699247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH5)) = q11EdgeS004G022082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P03AtanDown ^ 2) 4 1 q11EdgeS004G022082P03AtanH5 q11EdgeS004G022082P03AtanH4 q11EdgeS004G022082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58f1d0a0b145aebe : q11EdgeS004G022082P03AtanH3 = N3.frac (16050667860482267917421114050479941045630737268535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanH3_exact : hsum (-q11EdgeS004G022082P03AtanDown ^ 2) 3 3 = q11EdgeS004G022082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge8 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (-2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P03AtanH3 = N3.frac (16050667860482267917421114050479941045630737268535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58f1d0a0b145aebe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P03AtanH4 = N3.frac (13275652304380425091699247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c56e1bf34052c48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2503523486721758896521 : Int) * (13275652304380425091699247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3692878593952026117059872771310310083502957743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH4) = N3.frac (-3692878593952026117059872771310310083502957743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3692878593952026117059872771310310083502957743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16050667860482267917421114050479941045630737268535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH4)) = N3.frac (16050667860482267917421114050479941045630737268535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16050667860482267917421114050479941045630737268535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16050667860482267917421114050479941045630737268535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH4)) = q11EdgeS004G022082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P03AtanDown ^ 2) 3 2 q11EdgeS004G022082P03AtanH4 q11EdgeS004G022082P03AtanH3 q11EdgeS004G022082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7f4b2cbc4ba26e5 : q11EdgeS004G022082P03AtanH2 = N3.frac (19406615409729165167315404772991656198381770837506942512800248577608627011) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanH2_exact : hsum (-q11EdgeS004G022082P03AtanDown ^ 2) 2 4 = q11EdgeS004G022082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge8 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (-2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P03AtanH2 = N3.frac (19406615409729165167315404772991656198381770837506942512800248577608627011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7f4b2cbc4ba26e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P03AtanH3 = N3.frac (16050667860482267917421114050479941045630737268535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58f1d0a0b145aebe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2503523486721758896521 : Int) * (16050667860482267917421114050479941045630737268535 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-5740460566612491620173547036089495144110405624973205307483927322038105 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH3) = N3.frac (-5740460566612491620173547036089495144110405624973205307483927322038105) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-5740460566612491620173547036089495144110405624973205307483927322038105 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19406615409729165167315404772991656198381770837506942512800248577608627011 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH3)) = N3.frac (19406615409729165167315404772991656198381770837506942512800248577608627011) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19406615409729165167315404772991656198381770837506942512800248577608627011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19406615409729165167315404772991656198381770837506942512800248577608627011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH3)) = q11EdgeS004G022082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P03AtanDown ^ 2) 2 3 q11EdgeS004G022082P03AtanH3 q11EdgeS004G022082P03AtanH2 q11EdgeS004G022082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_649f06a0c83ebbd3 : q11EdgeS004G022082P03AtanH1 = N3.frac (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanH1_exact : hsum (-q11EdgeS004G022082P03AtanDown ^ 2) 1 5 = q11EdgeS004G022082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge8 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (-2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P03AtanH1 = N3.frac (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_649f06a0c83ebbd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P03AtanH2 = N3.frac (19406615409729165167315404772991656198381770837506942512800248577608627011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7f4b2cbc4ba26e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2503523486721758896521 : Int) * (19406615409729165167315404772991656198381770837506942512800248577608627011 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-48584917476033375218880791957413226659605152767652757054408186767396581769321782806469234528731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH2) = N3.frac (-48584917476033375218880791957413226659605152767652757054408186767396581769321782806469234528731) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-48584917476033375218880791957413226659605152767652757054408186767396581769321782806469234528731 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH2)) = N3.frac (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH2)) = q11EdgeS004G022082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P03AtanDown ^ 2) 1 4 q11EdgeS004G022082P03AtanH2 q11EdgeS004G022082P03AtanH1 q11EdgeS004G022082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_402d961e1c00fc7f : q11EdgeS004G022082P03AtanH0 = N3.frac (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanH0_exact : hsum (-q11EdgeS004G022082P03AtanDown ^ 2) 0 6 = q11EdgeS004G022082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge8 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (-2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P03AtanH0 = N3.frac (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_402d961e1c00fc7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P03AtanH1 = N3.frac (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_649f06a0c83ebbd3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2503523486721758896521 : Int) * (117333532223221954406069551463453126623169933271312944075924063869919895172627264902843507077925487 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-97915751233620159396253392233875435523425716348510394526282831757337080961824563477557225890969456935400278218327176909 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH1) = N3.frac (-97915751233620159396253392233875435523425716348510394526282831757337080961824563477557225890969456935400278218327176909) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-97915751233620159396253392233875435523425716348510394526282831757337080961824563477557225890969456935400278218327176909 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH1)) = N3.frac (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P03AtanDown ^ 2)) * q11EdgeS004G022082P03AtanH1)) = q11EdgeS004G022082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P03AtanDown ^ 2) 0 5 q11EdgeS004G022082P03AtanH1 q11EdgeS004G022082P03AtanH0 q11EdgeS004G022082P03AtanH1_exact hBridge33
theorem q11EdgeS004G022082P03AtanP0_exact : (q11EdgeS004G022082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a474a2ed63bea32b : q11EdgeS004G022082P03AtanP1 = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanP1_exact : (q11EdgeS004G022082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P03AtanP1 = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a474a2ed63bea32b
  have hBridge2 : q11EdgeS004G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge10 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2503523486721758896521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03AtanP0 * (q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2503523486721758896521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2503523486721758896521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P03AtanP0 * (q11EdgeS004G022082P03AtanDown ^ 2)) = q11EdgeS004G022082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03AtanDown ^ 2) 0 q11EdgeS004G022082P03AtanP0 q11EdgeS004G022082P03AtanP1 q11EdgeS004G022082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e0e8d91d705b071 : q11EdgeS004G022082P03AtanP2 = N3.frac (6267629848567472893860470289119211585903441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanP2_exact : (q11EdgeS004G022082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P03AtanP2 = N3.frac (6267629848567472893860470289119211585903441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e0e8d91d705b071
  have hBridge2 : q11EdgeS004G022082P03AtanP1 = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a474a2ed63bea32b
  have hBridge3 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge10 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2503523486721758896521 : Int) * (2503523486721758896521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6267629848567472893860470289119211585903441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03AtanP1 * (q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (6267629848567472893860470289119211585903441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6267629848567472893860470289119211585903441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6267629848567472893860470289119211585903441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P03AtanP1 * (q11EdgeS004G022082P03AtanDown ^ 2)) = q11EdgeS004G022082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03AtanDown ^ 2) 1 q11EdgeS004G022082P03AtanP1 q11EdgeS004G022082P03AtanP2 q11EdgeS004G022082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_329a081fd11ede58 : q11EdgeS004G022082P03AtanP3 = N3.frac (15691158531967009448752214144301468050729359058978511975016828761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanP3_exact : (q11EdgeS004G022082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P03AtanP3 = N3.frac (15691158531967009448752214144301468050729359058978511975016828761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_329a081fd11ede58
  have hBridge2 : q11EdgeS004G022082P03AtanP2 = N3.frac (6267629848567472893860470289119211585903441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e0e8d91d705b071
  have hBridge3 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge10 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6267629848567472893860470289119211585903441 : Int) * (2503523486721758896521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15691158531967009448752214144301468050729359058978511975016828761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03AtanP2 * (q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (15691158531967009448752214144301468050729359058978511975016828761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15691158531967009448752214144301468050729359058978511975016828761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15691158531967009448752214144301468050729359058978511975016828761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P03AtanP2 * (q11EdgeS004G022082P03AtanDown ^ 2)) = q11EdgeS004G022082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03AtanDown ^ 2) 2 q11EdgeS004G022082P03AtanP2 q11EdgeS004G022082P03AtanP3 q11EdgeS004G022082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4191e514e85f32b : q11EdgeS004G022082P03AtanP4 = N3.frac (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanP4_exact : (q11EdgeS004G022082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P03AtanP4 = N3.frac (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4191e514e85f32b
  have hBridge2 : q11EdgeS004G022082P03AtanP3 = N3.frac (15691158531967009448752214144301468050729359058978511975016828761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_329a081fd11ede58
  have hBridge3 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge10 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15691158531967009448752214144301468050729359058978511975016828761 : Int) * (2503523486721758896521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03AtanP3 * (q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P03AtanP3 * (q11EdgeS004G022082P03AtanDown ^ 2)) = q11EdgeS004G022082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03AtanDown ^ 2) 3 q11EdgeS004G022082P03AtanP3 q11EdgeS004G022082P03AtanP4 q11EdgeS004G022082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2476e1fdd5e8ef6d : q11EdgeS004G022082P03AtanP5 = N3.frac (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanP5_exact : (q11EdgeS004G022082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P03AtanP5 = N3.frac (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2476e1fdd5e8ef6d
  have hBridge2 : q11EdgeS004G022082P03AtanP4 = N3.frac (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4191e514e85f32b
  have hBridge3 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge10 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39283183918653923199303664548067896910426105674534322942412801808942511492944175640481 : Int) * (2503523486721758896521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03AtanP4 * (q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P03AtanP4 * (q11EdgeS004G022082P03AtanDown ^ 2)) = q11EdgeS004G022082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03AtanDown ^ 2) 4 q11EdgeS004G022082P03AtanP4 q11EdgeS004G022082P03AtanP5 q11EdgeS004G022082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_89a7147555188f4f : q11EdgeS004G022082P03AtanP6 = N3.frac (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanP6_exact : (q11EdgeS004G022082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P03AtanP6 = N3.frac (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89a7147555188f4f
  have hBridge2 : q11EdgeS004G022082P03AtanP5 = N3.frac (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2476e1fdd5e8ef6d
  have hBridge3 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50035222461 : Int) * (50035222461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2503523486721758896521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P03AtanDown ^ 2) = (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanDown) := pow_two q11EdgeS004G022082P03AtanDown
  have hBridge10 : (q11EdgeS004G022082P03AtanDown ^ 2) = N3.frac (2503523486721758896521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98346373573560597712456131277970450717683627260368880811002304133206580009296886767927024324493574977666601 : Int) * (2503523486721758896521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P03AtanP5 * (q11EdgeS004G022082P03AtanDown ^ 2)) = N3.frac (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P03AtanP5 * (q11EdgeS004G022082P03AtanDown ^ 2)) = q11EdgeS004G022082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P03AtanDown ^ 2) 5 q11EdgeS004G022082P03AtanP5 q11EdgeS004G022082P03AtanP6 q11EdgeS004G022082P03AtanP5_exact hBridge19
def q11EdgeS004G022082P03AtanSeries : QI := ⟨((111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173 : Rat) / (715 * 2 ^ 520)), ((111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G022082P03AtanShifted : QI := ⟨((119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301 : Rat) / (68187713623046875 * 2 ^ 520)), ((23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G022082P03AtanPositive : QI := ⟨((49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177 : Rat) / (13637542724609375 * 2 ^ 520)), ((248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G022082P03AtanValue : QI := ⟨((583661081163 : Rat) / 549755813888), ((145915270291 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a192b3ca24311717 : q11EdgeS004G022082P03AtanSeries.lo = N3.frac (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9d23c5ad8e1ca51 : q11EdgeS004G022082P03AtanSeries.hi = N3.frac (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanSeries_exact : atser q11EdgeS004G022082P03AtanRatio = q11EdgeS004G022082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P03AtanRatio q11EdgeS004G022082P03AtanDown q11EdgeS004G022082P03AtanUp q11EdgeS004G022082P03AtanH0 q11EdgeS004G022082P03AtanP6 q11EdgeS004G022082P03AtanSeries
    q11EdgeS004G022082P03AtanDown_exact q11EdgeS004G022082P03AtanUp_exact q11EdgeS004G022082P03AtanH0_exact q11EdgeS004G022082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P03AtanDown = N3.frac (50035222461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082P03AtanUp = N3.frac (25017611231) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G022082P03AtanH0 = N3.frac (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_402d961e1c00fc7f
  have hBridge7 : q11EdgeS004G022082P03AtanP6 = N3.frac (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89a7147555188f4f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50035222461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50035222461 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (50035222461 : Int) * (141925827543546352271679301067931777652610392889258782811159981777978282129964441141152937204516611272039274180282784958771 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (7101290354102862900778546538982961368019549385574675735354472641721849657199391726517127915051552098966345272739422565300731698155431 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanH0) = N3.frac (7101290354102862900778546538982961368019549385574675735354472641721849657199391726517127915051552098966345272739422565300731698155431) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50035222461 : Int) * (246212456075321075084626931824965751953535182390443677446511513367154340130184472951034355845162645303791869189326109157196795121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12319295012397880963860992935054042112701278186296059161527131999723342578935439805073041154766548628502463101730943598355910863035474412781 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanP6) = N3.frac (12319295012397880963860992935054042112701278186296059161527131999723342578935439805073041154766548628502463101730943598355910863035474412781) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12319295012397880963860992935054042112701278186296059161527131999723342578935439805073041154766548628502463101730943598355910863035474412781 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12319295012397880963860992935054042112701278186296059161527131999723342578935439805073041154766548628502463101730943598355910863035474412781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanP6) / (13 : Rat)) = N3.frac (12319295012397880963860992935054042112701278186296059161527131999723342578935439805073041154766548628502463101730943598355910863035474412781) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((7101290354102862900778546538982961368019549385574675735354472641721849657199391726517127915051552098966345272739422565300731698155431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12319295012397880963860992935054042112701278186296059161527131999723342578935439805073041154766548628502463101730943598355910863035474412781 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanH0) - ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanP6) / (13 : Rat))) = N3.frac (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((7101290354102862900778546538982961368019549385574675735354472641721849657199391726517127915051552098966345272739422565300731698155431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12319295012397880963860992935054042112701278186296059161527131999723342578935439805073041154766548628502463101730943598355910863035474412781 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (111604132401518429716935909528304318261719749307904633598364199467272578833310750587807683828481390337940698106929123695787775260902690963411046495618940047083 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanH0) + ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanP6) / (13 : Rat))) = N3.frac (111604132401518429716935909528304318261719749307904633598364199467272578833310750587807683828481390337940698106929123695787775260902690963411046495618940047083) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25017611231 : Int) * 1099511627776 - (50035222461 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G022082P03AtanUp - q11EdgeS004G022082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((111604132401518429716935909528304318261719749307904633598364199467272578833310750587807683828481390337940698106929123695787775260902690963411046495618940047083 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanH0) + ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P03AtanUp - q11EdgeS004G022082P03AtanDown)) = N3.frac (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082P03AtanSeries.lo = N3.frac (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a192b3ca24311717
  have hBridge52 : q11EdgeS004G022082P03AtanSeries.hi = N3.frac (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d23c5ad8e1ca51
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanH0) - ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanP6) / (13 : Rat))) = q11EdgeS004G022082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanH0) + ((q11EdgeS004G022082P03AtanDown * q11EdgeS004G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P03AtanUp - q11EdgeS004G022082P03AtanDown)) = q11EdgeS004G022082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_31429cfd8672ef54 : q11EdgeS004G022082P03AtanShifted.lo = N3.frac (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66db8d8ba93f4007 : q11EdgeS004G022082P03AtanShifted.hi = N3.frac (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanShifted_exact : atanS q11EdgeS004G022082P03AtanReduced = q11EdgeS004G022082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P03AtanReduced q11EdgeS004G022082P03AtanRatio q11EdgeS004G022082P03AtanIndex q11EdgeS004G022082P03AtanSeries q11EdgeS004G022082P03AtanShifted
    q11EdgeS004G022082P03AtanIndex_exact q11EdgeS004G022082P03AtanRatio_exact q11EdgeS004G022082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P03AtanSeries.lo = N3.frac (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a192b3ca24311717
  have hBridge9 : q11EdgeS004G022082P03AtanSeries.hi = N3.frac (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d23c5ad8e1ca51
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (111604132401518428361813458164537412237010526451960001201223598974706071065326230618240000145583011779906171082608774560516834070498895144260851561716754641173 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G022082P03AtanSeries.lo) = N3.frac (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (111604132403750479930411843973742160281021863216514881270369653840136876059442891381063816246867409201631094866308399951539580996272936266021737619612937522923 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G022082P03AtanSeries.hi) = N3.frac (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P03AtanShifted.lo = N3.frac (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31429cfd8672ef54
  have hBridge21 : q11EdgeS004G022082P03AtanShifted.hi = N3.frac (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66db8d8ba93f4007
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G022082P03AtanSeries.lo) = q11EdgeS004G022082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G022082P03AtanSeries.hi) = q11EdgeS004G022082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fc5c783ae6734aa4 : q11EdgeS004G022082P03AtanPositive.lo = N3.frac (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30fafc4c9ded933b : q11EdgeS004G022082P03AtanPositive.hi = N3.frac (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P03AtanPositive_exact : atanP q11EdgeS004G022082P03AtanMagnitude = q11EdgeS004G022082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P03AtanMagnitude q11EdgeS004G022082P03AtanReduced q11EdgeS004G022082P03AtanShifted q11EdgeS004G022082P03AtanPositive
    q11EdgeS004G022082P03AtanReduced_exact q11EdgeS004G022082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P03AtanMagnitude = N3.frac (689669152364672410637) (384978761412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384978761412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384978761412499999999 rfl
  have hInt7 : (1 : Int) * 384978761412500000000 < (689669152364672410637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304690390952172410636 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P03AtanShifted.lo = N3.frac (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31429cfd8672ef54
  have hBridge24 : q11EdgeS004G022082P03AtanShifted.hi = N3.frac (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66db8d8ba93f4007
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (23831786013642589543356066741480944564196415104382265367638212679364633450612752940815020499243800303588338210139951178320986094504733047377809312608769479133322597518354687 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P03AtanShifted.hi) = N3.frac (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (119158930068000082691159629917436094794294704620781940113307041829933210141898223870651235481396131314889290570883691496231859721610379454217198535947472733084883554998039301 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P03AtanShifted.lo) = N3.frac (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P03AtanPositive.lo = N3.frac (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc5c783ae6734aa4
  have hBridge46 : q11EdgeS004G022082P03AtanPositive.hi = N3.frac (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30fafc4c9ded933b
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P03AtanShifted.hi) = q11EdgeS004G022082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P03AtanShifted.lo) = q11EdgeS004G022082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P03AtanValue_exact : atanI q11EdgeS004G022082P03AtanArgument = q11EdgeS004G022082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P03AtanArgument q11EdgeS004G022082P03AtanMagnitude q11EdgeS004G022082P03AtanPositive q11EdgeS004G022082P03AtanValue
    q11EdgeS004G022082P03AtanMagnitude_exact q11EdgeS004G022082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P03AtanArgument = N3.frac (689669152364672410637) (384978761412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384978761412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384978761412499999999 rfl
  have hInt7 : (0 : Int) * 384978761412500000000 ≤ (689669152364672410637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689669152364672410637 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P03AtanPositive.lo = N3.frac (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc5c783ae6734aa4
  have hBridge10 : q11EdgeS004G022082P03AtanPositive.hi = N3.frac (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30fafc4c9ded933b
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1167322162326 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33552895582310003649395412415614448770292213850656995089714419005188254902313585370742211727514860040085211218730777186155045137233808584930408031331889549112399563275108352 rfl
  have hInt13 : (49696382171946289599415262235869526727643054146195279260576969310072246403941855480164680922025683351924921554932598327743233637113464080898710598434452565766629528615442177 : Int) * 1099511627776 < ((1167322162326 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13256590110604825091793200249020219106405767407758831399896647558586458386273260764088550592745569407172468364293331829276761631372352535732189913196187250887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P03AtanPositive.lo) = N3.frac (1167322162326) 1099511627776 := root129_rdn_cert (1167322162326 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1167322162328 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167764621550465188655526785835198866228789929263775256659131728438334188192890933088050715218030284576654839754092985427084657378577600136039480228675586155634922051457777663 rfl
  have hInt17 : (248481910859944313023867252111639132383432356948721649724686317648711584793115094898341639457165958116047777312485566770270680926056208912551196188483791519431442024284146939 : Int) * 1099511627776 ≤ (1167322162328 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66282806914108955050416277487974473154699977028303875788923604380539378250043297586103096383271862659633558161027559650074376464453205467273509493964797844365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS004G022082P03AtanPositive.hi) = N3.frac (1167322162328) 1099511627776 := root129_rup_cert (1167322162328 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P03AtanValue.lo = N3.frac (583661081163) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G022082P03AtanValue.hi = N3.frac (145915270291) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1167322162326 : Int) * 549755813888 = (583661081163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P03AtanPositive.lo) = q11EdgeS004G022082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1167322162328 : Int) * 137438953472 = (145915270291 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P03AtanPositive.hi) = q11EdgeS004G022082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P03 : EV := ⟨⟨((127340417527 : Rat) / 1099511627776), ((127340417559 : Rat) / 1099511627776)⟩, ⟨((1074720710949 : Rat) / 2199023255552), ((1074720710991 : Rat) / 2199023255552)⟩, ⟨((583661081163 : Rat) / 549755813888), ((145915270291 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G022082P03AtU_exact : edge q11EdgeS004G022082P03U q11EdgeS004G022082Y = q11EdgeS004G022082P03 := by
  refine q11Edge082_exact q11EdgeS004G022082P03U q11EdgeS004G022082Y q11EdgeS004G022082P03LogArgument q11EdgeS004G022082P03AtanArgument q11EdgeS004G022082P03LogValue q11EdgeS004G022082P03AtanValue q11EdgeS004G022082P03
    q11EdgeS004G022082P03LogArgument_exact q11EdgeS004G022082P03AtanArgument_exact q11EdgeS004G022082P03LogValue_exact q11EdgeS004G022082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P03U = N3.frac (2069007457094017231911) (1453486252458698101250) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (1453486252458698101250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1453486252458698101249 rfl
  have hInt18 : (0 : Int) * 1453486252458698101250 ≤ (2069007457094017231911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069007457094017231911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P03LogValue.lo = N3.frac (1074720710949) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082P03LogValue.hi = N3.frac (1074720710991) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1074720710949 : Int) * (2199023255552 : Int) = (1074720710949 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.lo) = N3.frac (1074720710949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1074720710991 : Int) * (2199023255552 : Int) = (1074720710991 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.hi) = N3.frac (1074720710991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P03AtanValue.lo = N3.frac (583661081163) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G022082P03AtanValue.hi = N3.frac (145915270291) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1074720710949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1124302544603 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1124302544603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2069007457094017231911 : Int) * (-1124302544603 : Int) * (3196250070781802463030295920640000 : Int) = (-2326190348813385917645067672426333 : Int) * 1453486252458698101250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2326190348813385917645067672426333) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (583661081163 : Int) * (4994140735596566348484837376 : Int) = (4213071002077732031676328125 : Int) * 1162789001966958481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.lo) = N3.frac (4213071002077732031676328125) (4994140735596566348484837376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2326190348813385917645067672426333 : Int) * 4994140735596566348484837376 + (4213071002077732031676328125 : Int) * 3196250070781802463030295920640000) * (3196250070781802463030295920640000 : Int) = (370175092516362582627782327573667 : Int) * 3196250070781802463030295920640000 * 4994140735596566348484837376 := rfl
  have hBridge57 : ((q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.lo)) = N3.frac (370175092516362582627782327573667) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1074720710991 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1124302544561 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1124302544561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1453486252458698101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2069007457094017231911 : Int) * (-1124302544561 : Int) * (3196250070781802463030295920640000 : Int) = (-2326190348726487604447118948686071 : Int) * 1453486252458698101250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2326190348726487604447118948686071) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1248535183899141587121209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (145915270291 : Int) * (1248535183899141587121209344 : Int) = (1053267750521237595863203125 : Int) * 1162789001966958481 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.hi) = N3.frac (1053267750521237595863203125) (1248535183899141587121209344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1248535183899141587121209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2326190348726487604447118948686071 : Int) * 1248535183899141587121209344 + (1053267750521237595863203125 : Int) * 3196250070781802463030295920640000) * (3196250070781802463030295920640000 : Int) = (370175092607880640962681051313929 : Int) * 3196250070781802463030295920640000 * 1248535183899141587121209344 := rfl
  have hBridge77 : ((q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.hi)) = N3.frac (370175092607880640962681051313929) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3196250070781802463030295920640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (127340417527 : Int) * 3196250070781802463030295920640000 ≤ (370175092516362582627782327573667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739190183777382326866194666094592 rfl
  have hInt80 : (370175092516362582627782327573667 : Int) * 1099511627776 < ((127340417527 : Int)+1) * 3196250070781802463030295920640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2457059887004420136164101254545407 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.lo))) = N3.frac (127340417527) 1099511627776 := root129_rdn_cert (127340417527 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3196250070781802463030295920640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((127340417559 : Int)-1) * 3196250070781802463030295920640000 < (370175092607880640962681051313929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2280607280244925860687427774971903 rfl
  have hInt84 : (370175092607880640962681051313929 : Int) * 1099511627776 ≤ (127340417559 : Int) * 3196250070781802463030295920640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 915642790536876602342868145668096 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.hi))) = N3.frac (127340417559) 1099511627776 := root129_rup_cert (127340417559 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P03.g.lo = N3.frac (127340417527) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (127340417527 : Int) * 1099511627776 = (127340417527 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.lo))) = q11EdgeS004G022082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P03.g.hi = N3.frac (127340417559) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (127340417559 : Int) * 1099511627776 = (127340417559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P03AtanValue.hi))) = q11EdgeS004G022082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P03.l.lo = N3.frac (1074720710949) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1074720710949 : Int) * 2199023255552 = (1074720710949 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.lo) = q11EdgeS004G022082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P03.l.hi = N3.frac (1074720710991) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1074720710991 : Int) * 2199023255552 = (1074720710991 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P03LogValue.hi) = q11EdgeS004G022082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P03.a.lo = N3.frac (583661081163) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (583661081163 : Int) * 549755813888 = (583661081163 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G022082P03AtanValue.lo = q11EdgeS004G022082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P03.a.hi = N3.frac (145915270291) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (145915270291 : Int) * 137438953472 = (145915270291 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G022082P03AtanValue.hi = q11EdgeS004G022082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P03_exact : edge (q11EdgeS004G022082X - pinnedEdge 3) q11EdgeS004G022082Y = q11EdgeS004G022082P03 := by
  rw [q11EdgeS004G022082P03U_exact]
  exact q11EdgeS004G022082P03AtU_exact

end Li2Lean.P0.Q11Data
end
