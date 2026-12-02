/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082P01U : Rat := ((1269565855706965967807 : Rat) / 625112612896104402500)
def q11EdgeS000G017082P01LogArgument : Rat := ((1612166557782248917968299989607288160389249 : Rat) / 390765778801794872145951760179882006250000)
def q11EdgeS000G017082P01AtanArgument : Rat := ((1269565855706965967807 : Rat) / 19211866262500000000)
theorem q11EdgeS000G017082P01U_exact : q11EdgeS000G017082X - pinnedEdge 1 = q11EdgeS000G017082P01U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (12 : Int) * 1250225225792208805000) * (625112612896104402500 : Int) = (1269565855706965967807 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 1) = N3.frac (1269565855706965967807) (625112612896104402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P01U = N3.frac (1269565855706965967807) (625112612896104402500) := rfl
  have hInt9 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269565855706965967807 : Int) * 625112612896104402500 = (1269565855706965967807 : Int) * 625112612896104402500 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 1) = q11EdgeS000G017082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P01LogArgument_exact : q11EdgeS000G017082P01U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P01LogArgument := by
  have hBridge1 : q11EdgeS000G017082P01U = N3.frac (1269565855706965967807) (625112612896104402500) := rfl
  have hInt2 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269565855706965967807 : Int) * (1269565855706965967807 : Int) * (390765778801794872145951760179882006250000 : Int) = (1611797461976960732249393739607288160389249 : Int) * 625112612896104402500 * 625112612896104402500 := rfl
  have hBridge6 : (q11EdgeS000G017082P01U * q11EdgeS000G017082P01U) = N3.frac (1611797461976960732249393739607288160389249) (390765778801794872145951760179882006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01U ^ 2) = (q11EdgeS000G017082P01U * q11EdgeS000G017082P01U) := pow_two q11EdgeS000G017082P01U
  have hBridge8 : (q11EdgeS000G017082P01U ^ 2) = N3.frac (1611797461976960732249393739607288160389249) (390765778801794872145951760179882006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611797461976960732249393739607288160389249 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 390765778801794872145951760179882006250000) * (390765778801794872145951760179882006250000 : Int) = (1612166557782248917968299989607288160389249 : Int) * 390765778801794872145951760179882006250000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P01U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (1612166557782248917968299989607288160389249) (390765778801794872145951760179882006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P01LogArgument = N3.frac (1612166557782248917968299989607288160389249) (390765778801794872145951760179882006250000) := rfl
  have hInt23 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612166557782248917968299989607288160389249 : Int) * 390765778801794872145951760179882006250000 = (1612166557782248917968299989607288160389249 : Int) * 390765778801794872145951760179882006250000 := rfl
  have hBridge26 : ((q11EdgeS000G017082P01U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P01AtanArgument_exact : q11EdgeS000G017082P01U / q11EdgeS000G017082Y = q11EdgeS000G017082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P01U = N3.frac (1269565855706965967807) (625112612896104402500) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269565855706965967807 : Int) * 250045045158441761 * (19211866262500000000 : Int) = (1269565855706965967807 : Int) * 625112612896104402500 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P01U / q11EdgeS000G017082Y) = N3.frac (1269565855706965967807) (19211866262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P01AtanArgument = N3.frac (1269565855706965967807) (19211866262500000000) := rfl
  have hInt10 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269565855706965967807 : Int) * 19211866262500000000 = (1269565855706965967807 : Int) * 19211866262500000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P01U / q11EdgeS000G017082Y) = q11EdgeS000G017082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P01LogK : Int := 2
def q11EdgeS000G017082P01LogDown : Rat := ((567026327647 : Rat) / 549755813888)
def q11EdgeS000G017082P01LogUp : Rat := ((1134052655295 : Rat) / 1099511627776)
def q11EdgeS000G017082P01LogY : Rat := ((17270513759 : Rat) / 1116782141535)
theorem q11EdgeS000G017082P01LogK_exact : logRed q11EdgeS000G017082P01LogArgument = q11EdgeS000G017082P01LogK := by
  have hBridge1 : q11EdgeS000G017082P01LogArgument = N3.frac (1612166557782248917968299989607288160389249) (390765778801794872145951760179882006250000) := rfl
  have hInt2 : (390765778801794872145951760179882006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (180153264062843397961267524375247902173249 : Int) * 1612166557782248917968299989607288160389249 + (-743251030036452945996180388614193825335180 : Int) * 390765778801794872145951760179882006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P01LogArgument.num = (1612166557782248917968299989607288160389249 : Int) ∧ q11EdgeS000G017082P01LogArgument.den = (390765778801794872145951760179882006250000 : Nat) := N3.canonical hInt2 (180153264062843397961267524375247902173249) (-743251030036452945996180388614193825335180) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612166557782248917968299989607288160389249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612166557782248917968299989607288160389249 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612166557782248917968299989607288160389249 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390765778801794872145951760179882006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390765778801794872145951760179882006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390765778801794872145951760179882006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612166557782248917968299989607288160389249 : Int) * 1 * (1563063115207179488583807040719528025000000 : Int) = (1612166557782248917968299989607288160389249 : Int) * 390765778801794872145951760179882006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612166557782248917968299989607288160389249) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612166557782248917968299989607288160389249 : Int) * 3 ≤ (4 : Int) * 1563063115207179488583807040719528025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1415752787481971200430328194056247618832253 rfl
  have hBridge42 : (q11EdgeS000G017082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt45 : (2 : Int) * 1563063115207179488583807040719528025000000 ≤ (1612166557782248917968299989607288160389249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710373442932387776737285887382808431167747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612166557782248917968299989607288160389249 : Int) - (Nat.log2 390765778801794872145951760179882006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G017082P01LogDown_exact : rdn (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK) = q11EdgeS000G017082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogArgument = N3.frac (1612166557782248917968299989607288160389249) (390765778801794872145951760179882006250000) := rfl
  have hInt10 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612166557782248917968299989607288160389249 : Int) * 1 * (1563063115207179488583807040719528025000000 : Int) = (1612166557782248917968299989607288160389249 : Int) * 390765778801794872145951760179882006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK) = N3.frac (1612166557782248917968299989607288160389249) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563063115207179488583807040719528025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134052655294 : Int) * 1563063115207179488583807040719528025000000 ≤ (1612166557782248917968299989607288160389249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377938392420882161280151152978119410180224 rfl
  have hInt18 : (1612166557782248917968299989607288160389249 : Int) * 1099511627776 < ((1134052655294 : Int)+1) * 1563063115207179488583807040719528025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185124722786297327303655887741408614819775 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK)) = N3.frac (1134052655294) 1099511627776 := root129_rdn_cert (1134052655294 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P01LogDown = N3.frac (567026327647) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134052655294 : Int) * 549755813888 = (567026327647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK)) = q11EdgeS000G017082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P01LogUp_exact : rup (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK) = q11EdgeS000G017082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogArgument = N3.frac (1612166557782248917968299989607288160389249) (390765778801794872145951760179882006250000) := rfl
  have hInt10 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612166557782248917968299989607288160389249 : Int) * 1 * (1563063115207179488583807040719528025000000 : Int) = (1612166557782248917968299989607288160389249 : Int) * 390765778801794872145951760179882006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK) = N3.frac (1612166557782248917968299989607288160389249) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563063115207179488583807040719528025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134052655295 : Int)-1) * 1563063115207179488583807040719528025000000 < (1612166557782248917968299989607288160389249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377938392420882161280151152978119410180223 rfl
  have hInt18 : (1612166557782248917968299989607288160389249 : Int) * 1099511627776 ≤ (1134052655295 : Int) * 1563063115207179488583807040719528025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185124722786297327303655887741408614819776 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK)) = N3.frac (1134052655295) 1099511627776 := root129_rup_cert (1134052655295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P01LogUp = N3.frac (1134052655295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134052655295 : Int) * 1099511627776 = (1134052655295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P01LogArgument / pow2z q11EdgeS000G017082P01LogK)) = q11EdgeS000G017082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P01LogY_exact : logCoordinate q11EdgeS000G017082P01LogDown = q11EdgeS000G017082P01LogY := by
  have hBridge1 : q11EdgeS000G017082P01LogDown = N3.frac (567026327647) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567026327647 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17270513759 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P01LogDown - (1 : Rat)) = N3.frac (17270513759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567026327647 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116782141535 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P01LogDown + (1 : Rat)) = N3.frac (1116782141535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17270513759 : Int) * 549755813888 * (1116782141535 : Int) = (17270513759 : Int) * 549755813888 * (1116782141535 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P01LogDown - (1 : Rat)) / (q11EdgeS000G017082P01LogDown + (1 : Rat))) = N3.frac (17270513759) (1116782141535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P01LogDown = ((q11EdgeS000G017082P01LogDown - (1 : Rat)) / (q11EdgeS000G017082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P01LogDown = N3.frac (17270513759) (1116782141535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt23 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17270513759 : Int) * 1116782141535 = (17270513759 : Int) * 1116782141535 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P01LogDown = q11EdgeS000G017082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P01LogH0 : Rat := ((232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732 : Rat) / 232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125)
def q11EdgeS000G017082P01LogH1 : Rat := ((62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847 : Rat) / 186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125)
def q11EdgeS000G017082P01LogH2 : Rat := ((29881725976768660481313295784955276849704428128502161398033667980903180512 : Rat) / 149383107112141306117201503326999446622526586880302346177211789678299578125)
def q11EdgeS000G017082P01LogH3 : Rat := ((17113834087982816339414883588754024789386373356727 : Rat) / 119774555359307601895263011251138269818157081298125)
def q11EdgeS000G017082P01LogH4 : Rat := ((1524656700441778529834356 : Rat) / 13719225868166508493718475)
def q11EdgeS000G017082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P01LogP1 : Rat := ((298270645499808310081 : Rat) / 1247202351651500772156225)
def q11EdgeS000G017082P01LogP2 : Rat := ((88965377966872319298248091316025046226561 : Rat) / 1555513705965033790847571574690107400235806250625)
def q11EdgeS000G017082P01LogP3 : Rat := ((26535760713313430527074291076404111718697415270612359266261441 : Rat) / 1940040352105731248275344199051940865227618011432498002301451814003890625)
def q11EdgeS000G017082P01LogP4 : Rat := ((7914838476788450729308115592094597223026574144960481520306973332602016944941886721 : Rat) / 2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625)
def q11EdgeS000G017082P01LogP5 : Rat := ((2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401 : Rat) / 3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625)
def q11EdgeS000G017082P01LogP6 : Rat := ((704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481 : Rat) / 3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625)
theorem q11EdgeS000G017082P01LogH6_exact : hsum (q11EdgeS000G017082P01LogY ^ 2) 6 0 = q11EdgeS000G017082P01LogH6 := by
  have hBridge1 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt2 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge6 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge8 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P01LogH5_exact : hsum (q11EdgeS000G017082P01LogY ^ 2) 5 1 = q11EdgeS000G017082P01LogH5 := by
  have hBridge1 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt2 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge6 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge8 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (298270645499808310081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247202351651500772156225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH6)) = q11EdgeS000G017082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 5 0 q11EdgeS000G017082P01LogH6 q11EdgeS000G017082P01LogH5 q11EdgeS000G017082P01LogH6_exact hBridge32
theorem q11EdgeS000G017082P01LogH4_exact : hsum (q11EdgeS000G017082P01LogY ^ 2) 4 2 = q11EdgeS000G017082P01LogH4 := by
  have hBridge1 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt2 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge6 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge8 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogH4 = N3.frac (1524656700441778529834356) (13719225868166508493718475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13719225868166508493718475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (298270645499808310081 : Int) * (1 : Int) * (13719225868166508493718475 : Int) = (298270645499808310081 : Int) * 1247202351651500772156225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH5) = N3.frac (298270645499808310081) (13719225868166508493718475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13719225868166508493718475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13719225868166508493718475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13719225868166508493718475 + (298270645499808310081 : Int) * 9) * (13719225868166508493718475 : Int) = (1524656700441778529834356 : Int) * 9 * 13719225868166508493718475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH5)) = N3.frac (1524656700441778529834356) (13719225868166508493718475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13719225868166508493718475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13719225868166508493718475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1524656700441778529834356 : Int) * 13719225868166508493718475 = (1524656700441778529834356 : Int) * 13719225868166508493718475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH5)) = q11EdgeS000G017082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 4 1 q11EdgeS000G017082P01LogH5 q11EdgeS000G017082P01LogH4 q11EdgeS000G017082P01LogH5_exact hBridge32
theorem q11EdgeS000G017082P01LogH3_exact : hsum (q11EdgeS000G017082P01LogY ^ 2) 3 3 = q11EdgeS000G017082P01LogH3 := by
  have hBridge1 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt2 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge6 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge8 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogH3 = N3.frac (17113834087982816339414883588754024789386373356727) (119774555359307601895263011251138269818157081298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P01LogH4 = N3.frac (1524656700441778529834356) (13719225868166508493718475) := rfl
  have hInt19 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13719225868166508493718475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17110650765615371699323287321591181402593868756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (298270645499808310081 : Int) * (1524656700441778529834356 : Int) * (17110650765615371699323287321591181402593868756875 : Int) = (454760338206377155942323880406198113214942836 : Int) * 1247202351651500772156225 * 13719225868166508493718475 := rfl
  have hBridge23 : ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH4) = N3.frac (454760338206377155942323880406198113214942836) (17110650765615371699323287321591181402593868756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17110650765615371699323287321591181402593868756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119774555359307601895263011251138269818157081298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17110650765615371699323287321591181402593868756875 + (454760338206377155942323880406198113214942836 : Int) * 7) * (119774555359307601895263011251138269818157081298125 : Int) = (17113834087982816339414883588754024789386373356727 : Int) * 7 * 17110650765615371699323287321591181402593868756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH4)) = N3.frac (17113834087982816339414883588754024789386373356727) (119774555359307601895263011251138269818157081298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119774555359307601895263011251138269818157081298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119774555359307601895263011251138269818157081298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17113834087982816339414883588754024789386373356727 : Int) * 119774555359307601895263011251138269818157081298125 = (17113834087982816339414883588754024789386373356727 : Int) * 119774555359307601895263011251138269818157081298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH4)) = q11EdgeS000G017082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 3 2 q11EdgeS000G017082P01LogH4 q11EdgeS000G017082P01LogH3 q11EdgeS000G017082P01LogH4_exact hBridge32
theorem q11EdgeS000G017082P01LogH2_exact : hsum (q11EdgeS000G017082P01LogY ^ 2) 2 4 = q11EdgeS000G017082P01LogH2 := by
  have hBridge1 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt2 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge6 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge8 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogH2 = N3.frac (29881725976768660481313295784955276849704428128502161398033667980903180512) (149383107112141306117201503326999446622526586880302346177211789678299578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P01LogH3 = N3.frac (17113834087982816339414883588754024789386373356727) (119774555359307601895263011251138269818157081298125) := rfl
  have hInt19 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119774555359307601895263011251138269818157081298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (298270645499808310081 : Int) * (17113834087982816339414883588754024789386373356727 : Int) * (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) = (5104554340399257872995119555387525199110752441692162591310045243264887 : Int) * 1247202351651500772156225 * 119774555359307601895263011251138269818157081298125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH3) = N3.frac (5104554340399257872995119555387525199110752441692162591310045243264887) (149383107112141306117201503326999446622526586880302346177211789678299578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149383107112141306117201503326999446622526586880302346177211789678299578125 + (5104554340399257872995119555387525199110752441692162591310045243264887 : Int) * 5) * (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) = (29881725976768660481313295784955276849704428128502161398033667980903180512 : Int) * 5 * 149383107112141306117201503326999446622526586880302346177211789678299578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH3)) = N3.frac (29881725976768660481313295784955276849704428128502161398033667980903180512) (149383107112141306117201503326999446622526586880302346177211789678299578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29881725976768660481313295784955276849704428128502161398033667980903180512 : Int) * 149383107112141306117201503326999446622526586880302346177211789678299578125 = (29881725976768660481313295784955276849704428128502161398033667980903180512 : Int) * 149383107112141306117201503326999446622526586880302346177211789678299578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH3)) = q11EdgeS000G017082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 2 3 q11EdgeS000G017082P01LogH3 q11EdgeS000G017082P01LogH2 q11EdgeS000G017082P01LogH3_exact hBridge32
theorem q11EdgeS000G017082P01LogH1_exact : hsum (q11EdgeS000G017082P01LogY ^ 2) 1 5 = q11EdgeS000G017082P01LogH1 := by
  have hBridge1 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt2 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge6 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge8 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogH1 = N3.frac (62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847) (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P01LogH2 = N3.frac (29881725976768660481313295784955276849704428128502161398033667980903180512) (149383107112141306117201503326999446622526586880302346177211789678299578125) := rfl
  have hInt19 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149383107112141306117201503326999446622526586880302346177211789678299578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (298270645499808310081 : Int) * (29881725976768660481313295784955276849704428128502161398033667980903180512 : Int) * (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) = (8912841695739178340299590441101638167909905143658754211334790678486959323742728271780812341472 : Int) * 1247202351651500772156225 * 149383107112141306117201503326999446622526586880302346177211789678299578125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH2) = N3.frac (8912841695739178340299590441101638167909905143658754211334790678486959323742728271780812341472) (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 + (8912841695739178340299590441101638167909905143658754211334790678486959323742728271780812341472 : Int) * 3) * (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) = (62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847 : Int) * 3 * 186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH2)) = N3.frac (62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847) (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847 : Int) * 186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 = (62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847 : Int) * 186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH2)) = q11EdgeS000G017082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 1 4 q11EdgeS000G017082P01LogH2 q11EdgeS000G017082P01LogH1 q11EdgeS000G017082P01LogH2_exact hBridge32
theorem q11EdgeS000G017082P01LogH0_exact : hsum (q11EdgeS000G017082P01LogY ^ 2) 0 6 = q11EdgeS000G017082P01LogH0 := by
  have hBridge1 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt2 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge6 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge8 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P01LogH0 = N3.frac (232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732) (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P01LogH1 = N3.frac (62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847) (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125) := rfl
  have hInt19 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (298270645499808310081 : Int) * (62112567004119294933087140892843571321026137069319723499104892415656064070742706232673168843200847 : Int) * (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) = (18526355453968756905758879121545837763990062854171273950747834137843142722970123827182719781764423005947712005937838607 : Int) * 1247202351651500772156225 * 186310962487270667264240523907207409048574681492528194234680672874932731334256890513204164092578125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH1) = N3.frac (18526355453968756905758879121545837763990062854171273950747834137843142722970123827182719781764423005947712005937838607) (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 + (18526355453968756905758879121545837763990062854171273950747834137843142722970123827182719781764423005947712005937838607 : Int) * 1) * (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) = (232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732 : Int) * 1 * 232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH1)) = N3.frac (232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732) (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732 : Int) * 232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 = (232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732 : Int) * 232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P01LogY ^ 2) * q11EdgeS000G017082P01LogH1)) = q11EdgeS000G017082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 0 5 q11EdgeS000G017082P01LogH1 q11EdgeS000G017082P01LogH0 q11EdgeS000G017082P01LogH1_exact hBridge32
theorem q11EdgeS000G017082P01LogP0_exact : (q11EdgeS000G017082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P01LogP0 := by
  have hBridge1 : q11EdgeS000G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P01LogP1_exact : (q11EdgeS000G017082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P01LogP1 := by
  have hBridge1 : q11EdgeS000G017082P01LogP1 = N3.frac (298270645499808310081) (1247202351651500772156225) := rfl
  have hBridge2 : q11EdgeS000G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt4 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge8 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge10 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (298270645499808310081 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1 * 1247202351651500772156225 := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogP0 * (q11EdgeS000G017082P01LogY ^ 2)) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298270645499808310081 : Int) * 1247202351651500772156225 = (298270645499808310081 : Int) * 1247202351651500772156225 := rfl
  have hBridge19 : (q11EdgeS000G017082P01LogP0 * (q11EdgeS000G017082P01LogY ^ 2)) = q11EdgeS000G017082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 0 q11EdgeS000G017082P01LogP0 q11EdgeS000G017082P01LogP1 q11EdgeS000G017082P01LogP0_exact hBridge19
theorem q11EdgeS000G017082P01LogP2_exact : (q11EdgeS000G017082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P01LogP2 := by
  have hBridge1 : q11EdgeS000G017082P01LogP2 = N3.frac (88965377966872319298248091316025046226561) (1555513705965033790847571574690107400235806250625) := rfl
  have hBridge2 : q11EdgeS000G017082P01LogP1 = N3.frac (298270645499808310081) (1247202351651500772156225) := rfl
  have hBridge3 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt4 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge8 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge10 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge9.trans hBridge8
  have hInt11 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1555513705965033790847571574690107400235806250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298270645499808310081 : Int) * (298270645499808310081 : Int) * (1555513705965033790847571574690107400235806250625 : Int) = (88965377966872319298248091316025046226561 : Int) * 1247202351651500772156225 * 1247202351651500772156225 := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogP1 * (q11EdgeS000G017082P01LogY ^ 2)) = N3.frac (88965377966872319298248091316025046226561) (1555513705965033790847571574690107400235806250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1555513705965033790847571574690107400235806250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1555513705965033790847571574690107400235806250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88965377966872319298248091316025046226561 : Int) * 1555513705965033790847571574690107400235806250625 = (88965377966872319298248091316025046226561 : Int) * 1555513705965033790847571574690107400235806250625 := rfl
  have hBridge19 : (q11EdgeS000G017082P01LogP1 * (q11EdgeS000G017082P01LogY ^ 2)) = q11EdgeS000G017082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 1 q11EdgeS000G017082P01LogP1 q11EdgeS000G017082P01LogP2 q11EdgeS000G017082P01LogP1_exact hBridge19
theorem q11EdgeS000G017082P01LogP3_exact : (q11EdgeS000G017082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P01LogP3 := by
  have hBridge1 : q11EdgeS000G017082P01LogP3 = N3.frac (26535760713313430527074291076404111718697415270612359266261441) (1940040352105731248275344199051940865227618011432498002301451814003890625) := rfl
  have hBridge2 : q11EdgeS000G017082P01LogP2 = N3.frac (88965377966872319298248091316025046226561) (1555513705965033790847571574690107400235806250625) := rfl
  have hBridge3 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt4 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge8 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge10 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge9.trans hBridge8
  have hInt11 : (1555513705965033790847571574690107400235806250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1940040352105731248275344199051940865227618011432498002301451814003890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88965377966872319298248091316025046226561 : Int) * (298270645499808310081 : Int) * (1940040352105731248275344199051940865227618011432498002301451814003890625 : Int) = (26535760713313430527074291076404111718697415270612359266261441 : Int) * 1555513705965033790847571574690107400235806250625 * 1247202351651500772156225 := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogP2 * (q11EdgeS000G017082P01LogY ^ 2)) = N3.frac (26535760713313430527074291076404111718697415270612359266261441) (1940040352105731248275344199051940865227618011432498002301451814003890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1940040352105731248275344199051940865227618011432498002301451814003890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1940040352105731248275344199051940865227618011432498002301451814003890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26535760713313430527074291076404111718697415270612359266261441 : Int) * 1940040352105731248275344199051940865227618011432498002301451814003890625 = (26535760713313430527074291076404111718697415270612359266261441 : Int) * 1940040352105731248275344199051940865227618011432498002301451814003890625 := rfl
  have hBridge19 : (q11EdgeS000G017082P01LogP2 * (q11EdgeS000G017082P01LogY ^ 2)) = q11EdgeS000G017082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 2 q11EdgeS000G017082P01LogP2 q11EdgeS000G017082P01LogP3 q11EdgeS000G017082P01LogP2_exact hBridge19
theorem q11EdgeS000G017082P01LogP4_exact : (q11EdgeS000G017082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P01LogP4 := by
  have hBridge1 : q11EdgeS000G017082P01LogP4 = N3.frac (7914838476788450729308115592094597223026574144960481520306973332602016944941886721) (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625) := rfl
  have hBridge2 : q11EdgeS000G017082P01LogP3 = N3.frac (26535760713313430527074291076404111718697415270612359266261441) (1940040352105731248275344199051940865227618011432498002301451814003890625) := rfl
  have hBridge3 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt4 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge8 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge10 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge9.trans hBridge8
  have hInt11 : (1940040352105731248275344199051940865227618011432498002301451814003890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26535760713313430527074291076404111718697415270612359266261441 : Int) * (298270645499808310081 : Int) * (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 : Int) = (7914838476788450729308115592094597223026574144960481520306973332602016944941886721 : Int) * 1940040352105731248275344199051940865227618011432498002301451814003890625 * 1247202351651500772156225 := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogP3 * (q11EdgeS000G017082P01LogY ^ 2)) = N3.frac (7914838476788450729308115592094597223026574144960481520306973332602016944941886721) (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7914838476788450729308115592094597223026574144960481520306973332602016944941886721 : Int) * 2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 = (7914838476788450729308115592094597223026574144960481520306973332602016944941886721 : Int) * 2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 := rfl
  have hBridge19 : (q11EdgeS000G017082P01LogP3 * (q11EdgeS000G017082P01LogY ^ 2)) = q11EdgeS000G017082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 3 q11EdgeS000G017082P01LogP3 q11EdgeS000G017082P01LogP4 q11EdgeS000G017082P01LogP3_exact hBridge19
theorem q11EdgeS000G017082P01LogP5_exact : (q11EdgeS000G017082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P01LogP5 := by
  have hBridge1 : q11EdgeS000G017082P01LogP5 = N3.frac (2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401) (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625) := rfl
  have hBridge2 : q11EdgeS000G017082P01LogP4 = N3.frac (7914838476788450729308115592094597223026574144960481520306973332602016944941886721) (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625) := rfl
  have hBridge3 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt4 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge8 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge10 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge9.trans hBridge8
  have hInt11 : (2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7914838476788450729308115592094597223026574144960481520306973332602016944941886721 : Int) * (298270645499808310081 : Int) * (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 : Int) = (2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401 : Int) * 2419622889445073600834292518275420896734736123279586938112736011362762744600738837833820312890625 * 1247202351651500772156225 := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogP4 * (q11EdgeS000G017082P01LogY ^ 2)) = N3.frac (2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401) (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401 : Int) * 3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 = (2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401 : Int) * 3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 := rfl
  have hBridge19 : (q11EdgeS000G017082P01LogP4 * (q11EdgeS000G017082P01LogY ^ 2)) = q11EdgeS000G017082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 4 q11EdgeS000G017082P01LogP4 q11EdgeS000G017082P01LogP5 q11EdgeS000G017082P01LogP4_exact hBridge19
theorem q11EdgeS000G017082P01LogP6_exact : (q11EdgeS000G017082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P01LogP6 := by
  have hBridge1 : q11EdgeS000G017082P01LogP6 = N3.frac (704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481) (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625) := rfl
  have hBridge2 : q11EdgeS000G017082P01LogP5 = N3.frac (2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401) (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625) := rfl
  have hBridge3 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hInt4 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge8 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge10 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge9.trans hBridge8
  have hInt11 : (3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2360763981498410771229163744542233647170752483488953806120087325105661148196492871573135867774744334401 : Int) * (298270645499808310081 : Int) * (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 : Int) = (704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481 : Int) * 3017759357825695061128906878658733450942689287834117152648418069294917612762956918418716235943110272357487317443837890625 * 1247202351651500772156225 := rfl
  have hBridge15 : (q11EdgeS000G017082P01LogP5 * (q11EdgeS000G017082P01LogY ^ 2)) = N3.frac (704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481) (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481 : Int) * 3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 = (704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481 : Int) * 3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 := rfl
  have hBridge19 : (q11EdgeS000G017082P01LogP5 * (q11EdgeS000G017082P01LogY ^ 2)) = q11EdgeS000G017082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01LogY ^ 2) 5 q11EdgeS000G017082P01LogP5 q11EdgeS000G017082P01LogP6 q11EdgeS000G017082P01LogP5_exact hBridge19
def q11EdgeS000G017082P01LogPositive : QI := ⟨((1558256347569 : Rat) / 1099511627776), ((779128173785 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P01LogPositive_exact : logPos q11EdgeS000G017082P01LogArgument q11EdgeS000G017082P01LogK = q11EdgeS000G017082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P01LogArgument q11EdgeS000G017082P01LogK q11EdgeS000G017082P01LogDown q11EdgeS000G017082P01LogUp q11EdgeS000G017082P01LogY q11EdgeS000G017082P01LogH0 q11EdgeS000G017082P01LogP6 q11EdgeS000G017082P01LogPositive
    q11EdgeS000G017082P01LogDown_exact q11EdgeS000G017082P01LogUp_exact q11EdgeS000G017082P01LogY_exact q11EdgeS000G017082P01LogH0_exact q11EdgeS000G017082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P01LogDown = N3.frac (567026327647) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G017082P01LogUp = N3.frac (1134052655295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082P01LogY = N3.frac (17270513759) (1116782141535) := rfl
  have hBridge7 : q11EdgeS000G017082P01LogH0 = N3.frac (232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732) (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125) := rfl
  have hBridge8 : q11EdgeS000G017082P01LogP6 = N3.frac (704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481) (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567026327647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567026327646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116782141535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116782141534 rfl
  have hInt15 : (0 : Int) * 1116782141535 ≤ (17270513759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17270513759 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G017082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17270513759 : Int) * (232385996908032488463831588535844021560351065226081192027878939169846499325470652842068332887401255394532471155181455416732 : Int) * (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 : Int) = (4013425556999106549633612223667120839035935720857341672568604330519158004518525129059653597150055579045146016457831949916315084815588 : Int) * 1116782141535 * 232367470552578519706925829656722475722587075163227020753928191335708656182747682718241150167619490971526523443175517578125 := rfl
  have hBridge21 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0) = N3.frac (4013425556999106549633612223667120839035935720857341672568604330519158004518525129059653597150055579045146016457831949916315084815588) (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4013425556999106549633612223667120839035935720857341672568604330519158004518525129059653597150055579045146016457831949916315084815588 : Int) * (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 : Int) = (8026851113998213099267224447334241678071871441714683345137208661038316009037050258119307194300111158090292032915663899832630169631176 : Int) * 1 * 259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) = N3.frac (8026851113998213099267224447334241678071871441714683345137208661038316009037050258119307194300111158090292032915663899832630169631176) (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4203296120002463396738516809198301584590557200824559950314104665227652317822801312420451671465165456836878696858066754685849571915661724960083640511474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17270513759 : Int) * (704146596634228503302283950650443486024810554511073107748391250583144005133216658788328603025739709402184390393792963396481 : Int) * (4203296120002463396738516809198301584590557200824559950314104665227652317822801312420451671465165456836878696858066754685849571915661724960083640511474609375 : Int) = (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079 : Int) * 1116782141535 * 3763756567798529680254175402561633320585203890999073442946112059336273327886154907630600081276545425482342929250883577244298767927702636962890625 := rfl
  have hBridge31 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) = N3.frac (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079) (4203296120002463396738516809198301584590557200824559950314104665227652317822801312420451671465165456836878696858066754685849571915661724960083640511474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116782141535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17270513759 : Int) * (17270513759 : Int) * (1247202351651500772156225 : Int) = (298270645499808310081 : Int) * 1116782141535 * 1116782141535 := rfl
  have hBridge36 : (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) = N3.frac (298270645499808310081) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G017082P01LogY ^ 2) = (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogY) := pow_two q11EdgeS000G017082P01LogY
  have hBridge38 : (q11EdgeS000G017082P01LogY ^ 2) = N3.frac (298270645499808310081) (1247202351651500772156225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247202351651500772156225 - (298270645499808310081 : Int) * 1) * (1247202351651500772156225 : Int) = (1246904081006000963846144 : Int) * 1 * 1247202351651500772156225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2)) = N3.frac (1246904081006000963846144) (1247202351651500772156225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4203296120002463396738516809198301584590557200824559950314104665227652317822801312420451671465165456836878696858066754685849571915661724960083640511474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247202351651500772156225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4202290894310513855845656399366990327576525664777703697074740870024039207106162440911149669341868007571979452804673787886416547545329873338132070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1246904081006000963846144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079 : Int) * 1247202351651500772156225 * (4202290894310513855845656399366990327576525664777703697074740870024039207106162440911149669341868007571979452804673787886416547545329873338132070400000000000 : Int) = (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079 : Int) * 4203296120002463396738516809198301584590557200824559950314104665227652317822801312420451671465165456836878696858066754685849571915661724960083640511474609375 * (1246904081006000963846144 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))) = N3.frac (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079) (4202290894310513855845656399366990327576525664777703697074740870024039207106162440911149669341868007571979452804673787886416547545329873338132070400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4202290894310513855845656399366990327576525664777703697074740870024039207106162440911149669341868007571979452804673787886416547545329873338132070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079 : Int) * (2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 : Int) = (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079 : Int) * 1 * 4202290894310513855845656399366990327576525664777703697074740870024039207106162440911149669341868007571979452804673787886416547545329873338132070400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2)))) = N3.frac (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079) (2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G017082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G017082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G017082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G017082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134052655295 : Int) * 549755813888 - (567026327647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G017082P01LogUp - q11EdgeS000G017082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134052655294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567026327647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134052655294 : Int) = (1 : Int) * 1099511627776 * (567026327647 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G017082P01LogUp - q11EdgeS000G017082P01LogDown) / q11EdgeS000G017082P01LogDown) = N3.frac (1) (1134052655294) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (53929399810318261150019257125209709203898746031313864112459174498641836491195751325026420756553972763840402977659980277875679026831733374506028236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8026851113998213099267224447334241678071871441714683345137208661038316009037050258119307194300111158090292032915663899832630169631176 : Int) * 2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 - (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079 : Int) * 259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875) * (53929399810318261150019257125209709203898746031313864112459174498641836491195751325026420756553972763840402977659980277875679026831733374506028236800000000000 : Int) = (1668118901945322830585928575147497786213549661436040960893103859832031596457932532046050239070975423893564873988847304046078087188999999249047806928092790863 : Int) * 259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 * 2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) = N3.frac (1668118901945322830585928575147497786213549661436040960893103859832031596457932532046050239070975423893564873988847304046078087188999999249047806928092790863) (53929399810318261150019257125209709203898746031313864112459174498641836491195751325026420756553972763840402977659980277875679026831733374506028236800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G017082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (53929399810318261150019257125209709203898746031313864112459174498641836491195751325026420756553972763840402977659980277875679026831733374506028236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (526654295022639269043156807863376066444323691712049454223234125963299184484333509033461140200722390271878935328710744901129677996403646235410432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1668118901945322830585928575147497786213549661436040960893103859832031596457932532046050239070975423893564873988847304046078087188999999249047806928092790863 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 53929399810318261150019257125209709203898746031313864112459174498641836491195751325026420756553972763840402977659980277875679026831733374506028236800000000000) * (526654295022639269043156807863376066444323691712049454223234125963299184484333509033461140200722390271878935328710744901129677996403646235410432000000000000000000000 : Int) = (746388103101265888620979085126966971150259144122052601057483867388093030108296779399806223914883737445863461736957951074608752869946778414326829265323479297230760663 : Int) * 53929399810318261150019257125209709203898746031313864112459174498641836491195751325026420756553972763840402977659980277875679026831733374506028236800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) + ((q11EdgeS000G017082P01LogK : Rat) * L2.lo)) = N3.frac (746388103101265888620979085126966971150259144122052601057483867388093030108296779399806223914883737445863461736957951074608752869946778414326829265323479297230760663) (526654295022639269043156807863376066444323691712049454223234125963299184484333509033461140200722390271878935328710744901129677996403646235410432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8026851113998213099267224447334241678071871441714683345137208661038316009037050258119307194300111158090292032915663899832630169631176 : Int) * 2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 + (12160973485524466456632071905833361224843414897051907625223480603311405314131584933531837407169286682383087178951028802536308482682079 : Int) * 259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875) * (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 : Int) = (1000871341167193698351931703071852825294994064676324244061587493078048156629616402430212134726260507152091704985449196457464251398511691236546802458122282551 : Int) * 259503841386779689054540828615441140346637840371300681918949815783501945168605975426636061692755619340187988558922936401780474169921875 * 2101145447155256927922828199683495163788262832388851848537370435012019603553081220455574834670934003785989726402336893943208273772664936669066035200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) = N3.frac (1000871341167193698351931703071852825294994064676324244061587493078048156629616402430212134726260507152091704985449196457464251398511691236546802458122282551) (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134052655294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1000871341167193698351931703071852825294994064676324244061587493078048156629616402430212134726260507152091704985449196457464251398511691236546802458122282551 : Int) * 1134052655294 + (1 : Int) * 32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000) * (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 : Int) = (1000871341195726447457662008383758156986515617531409188137128099179152488954873758484011760207670594378066073886219308696890713627758028586465194778122282551 : Int) * 32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 * 1134052655294 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) + ((q11EdgeS000G017082P01LogUp - q11EdgeS000G017082P01LogDown) / q11EdgeS000G017082P01LogDown)) = N3.frac (1000871341195726447457662008383758156986515617531409188137128099179152488954873758484011760207670594378066073886219308696890713627758028586465194778122282551) (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G017082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1579962885067917807129470423590128199332971075136148362669702377889897553453000527100383420602167170815636805986132234703389033989210938706231296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1000871341195726447457662008383758156986515617531409188137128099179152488954873758484011760207670594378066073886219308696890713627758028586465194778122282551 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000) * (1579962885067917807129470423590128199332971075136148362669702377889897553453000527100383420602167170815636805986132234703389033989210938706231296000000000000000000000 : Int) = (2239164309305190866506043707679125591118668493363229886309460600138766891497500946043888975482664896011025876148411728887197955137552737848961314234127893364475838331 : Int) * 32357639886190956690011554275125825522339247618788318467475504699185101894717450795015852453932383658304241786595988166725407416099040024703616942080000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) + ((q11EdgeS000G017082P01LogUp - q11EdgeS000G017082P01LogDown) / q11EdgeS000G017082P01LogDown)) + ((q11EdgeS000G017082P01LogK : Rat) * L2.hi)) = N3.frac (2239164309305190866506043707679125591118668493363229886309460600138766891497500946043888975482664896011025876148411728887197955137552737848961314234127893364475838331) (1579962885067917807129470423590128199332971075136148362669702377889897553453000527100383420602167170815636805986132234703389033989210938706231296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (526654295022639269043156807863376066444323691712049454223234125963299184484333509033461140200722390271878935328710744901129677996403646235410432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558256347569 : Int) * 526654295022639269043156807863376066444323691712049454223234125963299184484333509033461140200722390271878935328710744901129677996403646235410432000000000000000000000 ≤ (746388103101265888620979085126966971150259144122052601057483867388093030108296779399806223914883737445863461736957951074608752869946778414326829265323479297230760663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9327418014372935881238024187766098274098801612154876413228099139720993020901819957850032514492835979765353189216233667482264599035682824213105290030185673798975488 rfl
  have hInt114 : (746388103101265888620979085126966971150259144122052601057483867388093030108296779399806223914883737445863461736957951074608752869946778414326829265323479297230760663 : Int) * 1099511627776 < ((1558256347569 : Int)+1) * 526654295022639269043156807863376066444323691712049454223234125963299184484333509033461140200722390271878935328710744901129677996403646235410432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517326877008266333161918783675609968170224890099894577810006026823578191463431689075611107686229554292113582139494511233647413397367963411197326709969814326201024511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) + ((q11EdgeS000G017082P01LogK : Rat) * L2.lo))) = N3.frac (1558256347569) 1099511627776 := root129_rdn_cert (1558256347569 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1579962885067917807129470423590128199332971075136148362669702377889897553453000527100383420602167170815636805986132234703389033989210938706231296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558256347570 : Int)-1) * 1579962885067917807129470423590128199332971075136148362669702377889897553453000527100383420602167170815636805986132234703389033989210938706231296000000000000000000000 < (2239164309305190866506043707679125591118668493363229886309460600138766891497500946043888975482664896011025876148411728887197955137552737848961314234127893364475838331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559822560963664207313225610159114300752728104816428420127453484571293957541043763350112882284490358801262071854558570714197676682949878536879380940578256340025081855 rfl
  have hInt118 : (2239164309305190866506043707679125591118668493363229886309460600138766891497500946043888975482664896011025876148411728887197955137552737848961314234127893364475838331 : Int) * 1099511627776 ≤ (1558256347570 : Int) * 1579962885067917807129470423590128199332971075136148362669702377889897553453000527100383420602167170815636805986132234703389033989210938706231296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20140324104253599816244813431013898580242970319719942542248893318603595911956763750270538317676812014374734131573663989191357306261060169351915059421743659974918144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) + ((q11EdgeS000G017082P01LogUp - q11EdgeS000G017082P01LogDown) / q11EdgeS000G017082P01LogDown)) + ((q11EdgeS000G017082P01LogK : Rat) * L2.hi))) = N3.frac (1558256347570) 1099511627776 := root129_rup_cert (1558256347570 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G017082P01LogPositive.lo = N3.frac (1558256347569) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G017082P01LogPositive.hi = N3.frac (779128173785) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558256347569 : Int) * 1099511627776 = (1558256347569 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) + ((q11EdgeS000G017082P01LogK : Rat) * L2.lo))) = q11EdgeS000G017082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558256347570 : Int) * 549755813888 = (779128173785 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P01LogY * q11EdgeS000G017082P01LogP6) / ((1 : Rat) - (q11EdgeS000G017082P01LogY ^ 2))))) + ((q11EdgeS000G017082P01LogUp - q11EdgeS000G017082P01LogDown) / q11EdgeS000G017082P01LogDown)) + ((q11EdgeS000G017082P01LogK : Rat) * L2.hi))) = q11EdgeS000G017082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G017082P01LogValue : QI := ⟨((1558256347569 : Rat) / 1099511627776), ((779128173785 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P01LogValue_exact : logI q11EdgeS000G017082P01LogArgument = q11EdgeS000G017082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P01LogArgument q11EdgeS000G017082P01LogK q11EdgeS000G017082P01LogPositive q11EdgeS000G017082P01LogValue q11EdgeS000G017082P01LogK_exact q11EdgeS000G017082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P01LogArgument = N3.frac (1612166557782248917968299989607288160389249) (390765778801794872145951760179882006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390765778801794872145951760179882006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390765778801794872145951760179882006249999 rfl
  have hInt7 : (0 : Int) * 390765778801794872145951760179882006250000 < (1612166557782248917968299989607288160389249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612166557782248917968299989607288160389248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P01LogPositive.lo = N3.frac (1558256347569) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082P01LogPositive.hi = N3.frac (779128173785) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G017082P01LogValue.lo = N3.frac (1558256347569) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082P01LogValue.hi = N3.frac (779128173785) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558256347569 : Int) * 1099511627776 = (1558256347569 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082P01LogPositive.lo = q11EdgeS000G017082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779128173785 : Int) * 549755813888 = (779128173785 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G017082P01LogPositive.hi = q11EdgeS000G017082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P01AtanMagnitude : Rat := ((1269565855706965967807 : Rat) / 19211866262500000000)
def q11EdgeS000G017082P01AtanReduced : Rat := ((19211866262500000000 : Rat) / 1269565855706965967807)
def q11EdgeS000G017082P01AtanRatio : Rat := ((19211866262500000000 : Rat) / 1269565855706965967807)
def q11EdgeS000G017082P01AtanDown : Rat := ((16638499099 : Rat) / 1099511627776)
def q11EdgeS000G017082P01AtanUp : Rat := ((4159624775 : Rat) / 274877906944)
def q11EdgeS000G017082P01AtanIndex : Nat := 0
theorem q11EdgeS000G017082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P01AtanArgument = q11EdgeS000G017082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P01AtanArgument = N3.frac (1269565855706965967807) (19211866262500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt5 : (0 : Int) * 19211866262500000000 ≤ (1269565855706965967807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269565855706965967807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P01AtanMagnitude = N3.frac (1269565855706965967807) (19211866262500000000) := rfl
  have hInt8 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269565855706965967807 : Int) * 19211866262500000000 = (1269565855706965967807 : Int) * 19211866262500000000 := rfl
  have hBridge11 : q11EdgeS000G017082P01AtanArgument = q11EdgeS000G017082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P01AtanMagnitude = q11EdgeS000G017082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P01AtanMagnitude = N3.frac (1269565855706965967807) (19211866262500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt5 : (1 : Int) * 19211866262500000000 < (1269565855706965967807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250353989444465967806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 19211866262500000000 * (1269565855706965967807 : Int) = (19211866262500000000 : Int) * 1 * (1269565855706965967807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P01AtanMagnitude) = N3.frac (19211866262500000000) (1269565855706965967807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P01AtanReduced = N3.frac (19211866262500000000) (1269565855706965967807) := rfl
  have hInt14 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19211866262500000000 : Int) * 1269565855706965967807 = (19211866262500000000 : Int) * 1269565855706965967807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P01AtanMagnitude) = q11EdgeS000G017082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P01AtanIndex_exact : atIdx q11EdgeS000G017082P01AtanReduced = q11EdgeS000G017082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P01AtanReduced = N3.frac (19211866262500000000) (1269565855706965967807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269565855706965967807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269565855706965967806 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (19211866262500000000 : Int) * 8 < (1 : Int) * 1269565855706965967807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1115870925606965967806 rfl
  have hBridge13 : q11EdgeS000G017082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P01AtanIndex]
theorem q11EdgeS000G017082P01AtanRatio_exact : (q11EdgeS000G017082P01AtanReduced - (q11EdgeS000G017082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P01AtanReduced * ((q11EdgeS000G017082P01AtanIndex : Rat) / 4)) = q11EdgeS000G017082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P01AtanReduced = N3.frac (19211866262500000000) (1269565855706965967807) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((19211866262500000000 : Int) * 1 - (0 : Int) * 1269565855706965967807) * (1269565855706965967807 : Int) = (19211866262500000000 : Int) * 1269565855706965967807 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P01AtanReduced - ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (19211866262500000000) (1269565855706965967807) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19211866262500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269565855706965967807 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P01AtanReduced * ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P01AtanReduced * ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (19211866262500000000 : Int) * 1 * (1269565855706965967807 : Int) = (19211866262500000000 : Int) * 1269565855706965967807 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P01AtanReduced - ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P01AtanReduced * ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19211866262500000000) (1269565855706965967807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P01AtanRatio = N3.frac (19211866262500000000) (1269565855706965967807) := rfl
  have hInt35 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269565855706965967807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19211866262500000000 : Int) * 1269565855706965967807 = (19211866262500000000 : Int) * 1269565855706965967807 := rfl
  have hBridge38 : ((q11EdgeS000G017082P01AtanReduced - ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P01AtanReduced * ((q11EdgeS000G017082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P01AtanDown_exact : rdn q11EdgeS000G017082P01AtanRatio = q11EdgeS000G017082P01AtanDown := by
  have hBridge1 : q11EdgeS000G017082P01AtanRatio = N3.frac (19211866262500000000) (1269565855706965967807) := rfl
  have hInt2 : 0 < (1269565855706965967807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16638499099 : Int) * 1269565855706965967807 ≤ (19211866262500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594675043819567494107 rfl
  have hInt4 : (19211866262500000000 : Int) * 1099511627776 < ((16638499099 : Int)+1) * 1269565855706965967807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674890811887398473699 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P01AtanRatio) = N3.frac (16638499099) 1099511627776 := root129_rdn_cert (16638499099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16638499099 : Int) * 1099511627776 = (16638499099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P01AtanRatio) = q11EdgeS000G017082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P01AtanUp_exact : rup q11EdgeS000G017082P01AtanRatio = q11EdgeS000G017082P01AtanUp := by
  have hBridge1 : q11EdgeS000G017082P01AtanRatio = N3.frac (19211866262500000000) (1269565855706965967807) := rfl
  have hInt2 : 0 < (1269565855706965967807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16638499100 : Int)-1) * 1269565855706965967807 < (19211866262500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594675043819567494106 rfl
  have hInt4 : (19211866262500000000 : Int) * 1099511627776 ≤ (16638499100 : Int) * 1269565855706965967807 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 674890811887398473700 rfl
  have hBridge5 : (rup q11EdgeS000G017082P01AtanRatio) = N3.frac (16638499100) 1099511627776 := root129_rup_cert (16638499100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P01AtanUp = N3.frac (4159624775) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16638499100 : Int) * 274877906944 = (4159624775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P01AtanRatio) = q11EdgeS000G017082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P01AtanH0 : Rat := ((8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G017082P01AtanH1 : Rat := ((2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G017082P01AtanH2 : Rat := ((1224224773761367491897965384614570079456812385943129754966878146045689378093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G017082P01AtanH3 : Rat := ((144662896671620571889238290690752460055339912672335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G017082P01AtanH4 : Rat := ((13295692458890514107461727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P01AtanP1 : Rat := ((276839652267423811801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P01AtanP2 : Rat := ((76640193067548134062520161622176666863601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P01AtanP3 : Rat := ((21217044398528250494405724870511253206456308134157106761155401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P01AtanP4 : Rat := ((5873719193431053067245588921557822170867834969200852293683203909022338614338687201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P01AtanP5 : Rat := ((1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P01AtanP6 : Rat := ((450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P01AtanH6_exact : hsum (-q11EdgeS000G017082P01AtanDown ^ 2) 6 0 = q11EdgeS000G017082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge8 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (-276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P01AtanH5_exact : hsum (-q11EdgeS000G017082P01AtanDown ^ 2) 5 1 = q11EdgeS000G017082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge8 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (-276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-276839652267423811801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH6)) = q11EdgeS000G017082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P01AtanDown ^ 2) 5 0 q11EdgeS000G017082P01AtanH6 q11EdgeS000G017082P01AtanH5 q11EdgeS000G017082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3adbf00a72a7bea : q11EdgeS000G017082P01AtanH4 = N3.frac (13295692458890514107461727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanH4_exact : hsum (-q11EdgeS000G017082P01AtanDown ^ 2) 4 2 = q11EdgeS000G017082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge8 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (-276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P01AtanH4 = N3.frac (13295692458890514107461727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3adbf00a72a7bea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-276839652267423811801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-276839652267423811801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH5) = N3.frac (-276839652267423811801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-276839652267423811801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295692458890514107461727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH5)) = N3.frac (13295692458890514107461727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295692458890514107461727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295692458890514107461727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH5)) = q11EdgeS000G017082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P01AtanDown ^ 2) 4 1 q11EdgeS000G017082P01AtanH5 q11EdgeS000G017082P01AtanH4 q11EdgeS000G017082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b398cc8dd902d8e : q11EdgeS000G017082P01AtanH3 = N3.frac (144662896671620571889238290690752460055339912672335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanH3_exact : hsum (-q11EdgeS000G017082P01AtanDown ^ 2) 3 3 = q11EdgeS000G017082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge8 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (-276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P01AtanH3 = N3.frac (144662896671620571889238290690752460055339912672335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b398cc8dd902d8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P01AtanH4 = N3.frac (13295692458890514107461727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3adbf00a72a7bea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-276839652267423811801 : Int) * (13295692458890514107461727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3680774876973858989501106879936984371058440327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH4) = N3.frac (-3680774876973858989501106879936984371058440327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3680774876973858989501106879936984371058440327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144662896671620571889238290690752460055339912672335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH4)) = N3.frac (144662896671620571889238290690752460055339912672335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144662896671620571889238290690752460055339912672335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144662896671620571889238290690752460055339912672335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH4)) = q11EdgeS000G017082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P01AtanDown ^ 2) 3 2 q11EdgeS000G017082P01AtanH4 q11EdgeS000G017082P01AtanH3 q11EdgeS000G017082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5591bba0ed927c0d : q11EdgeS000G017082P01AtanH2 = N3.frac (1224224773761367491897965384614570079456812385943129754966878146045689378093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanH2_exact : hsum (-q11EdgeS000G017082P01AtanDown ^ 2) 2 4 = q11EdgeS000G017082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge8 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (-276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P01AtanH2 = N3.frac (1224224773761367491897965384614570079456812385943129754966878146045689378093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5591bba0ed927c0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P01AtanH3 = N3.frac (144662896671620571889238290690752460055339912672335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b398cc8dd902d8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-276839652267423811801 : Int) * (144662896671620571889238290690752460055339912672335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-40048426010569700651956680054490402326790918334836602278990290019225335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH3) = N3.frac (-40048426010569700651956680054490402326790918334836602278990290019225335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-40048426010569700651956680054490402326790918334836602278990290019225335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224224773761367491897965384614570079456812385943129754966878146045689378093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH3)) = N3.frac (1224224773761367491897965384614570079456812385943129754966878146045689378093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224224773761367491897965384614570079456812385943129754966878146045689378093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224224773761367491897965384614570079456812385943129754966878146045689378093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH3)) = q11EdgeS000G017082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P01AtanDown ^ 2) 2 3 q11EdgeS000G017082P01AtanH3 q11EdgeS000G017082P01AtanH2 q11EdgeS000G017082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7aed5d861bded73a : q11EdgeS000G017082P01AtanH1 = N3.frac (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanH1_exact : hsum (-q11EdgeS000G017082P01AtanDown ^ 2) 1 5 = q11EdgeS000G017082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge8 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (-276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P01AtanH1 = N3.frac (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aed5d861bded73a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P01AtanH2 = N3.frac (1224224773761367491897965384614570079456812385943129754966878146045689378093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5591bba0ed927c0d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-276839652267423811801 : Int) * (1224224773761367491897965384614570079456812385943129754966878146045689378093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-338913960665262563001627299622464622236415659804969944961697126958879489847984772230447164275493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH2) = N3.frac (-338913960665262563001627299622464622236415659804969944961697126958879489847984772230447164275493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-338913960665262563001627299622464622236415659804969944961697126958879489847984772230447164275493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH2)) = N3.frac (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH2)) = q11EdgeS000G017082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P01AtanDown ^ 2) 1 4 q11EdgeS000G017082P01AtanH2 q11EdgeS000G017082P01AtanH1 q11EdgeS000G017082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e267f609d99f81df : q11EdgeS000G017082P01AtanH0 = N3.frac (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanH0_exact : hsum (-q11EdgeS000G017082P01AtanDown ^ 2) 0 6 = q11EdgeS000G017082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge8 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (-276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P01AtanH0 = N3.frac (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e267f609d99f81df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P01AtanH1 = N3.frac (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aed5d861bded73a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-276839652267423811801 : Int) * (2466726112527985882603248443326210227743887307662128979343871359907704903786791850504290763247469787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-682887599231221751682092598134845753586773165775143388413062301076659448697740951010167715463063905727268131908121556387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH1) = N3.frac (-682887599231221751682092598134845753586773165775143388413062301076659448697740951010167715463063905727268131908121556387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-682887599231221751682092598134845753586773165775143388413062301076659448697740951010167715463063905727268131908121556387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH1)) = N3.frac (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P01AtanDown ^ 2)) * q11EdgeS000G017082P01AtanH1)) = q11EdgeS000G017082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P01AtanDown ^ 2) 0 5 q11EdgeS000G017082P01AtanH1 q11EdgeS000G017082P01AtanH0 q11EdgeS000G017082P01AtanH1_exact hBridge33
theorem q11EdgeS000G017082P01AtanP0_exact : (q11EdgeS000G017082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab6eeff93537c81c : q11EdgeS000G017082P01AtanP1 = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanP1_exact : (q11EdgeS000G017082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P01AtanP1 = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab6eeff93537c81c
  have hBridge2 : q11EdgeS000G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge10 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (276839652267423811801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01AtanP0 * (q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276839652267423811801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (276839652267423811801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P01AtanP0 * (q11EdgeS000G017082P01AtanDown ^ 2)) = q11EdgeS000G017082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01AtanDown ^ 2) 0 q11EdgeS000G017082P01AtanP0 q11EdgeS000G017082P01AtanP1 q11EdgeS000G017082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6e8fa909948d6499 : q11EdgeS000G017082P01AtanP2 = N3.frac (76640193067548134062520161622176666863601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanP2_exact : (q11EdgeS000G017082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P01AtanP2 = N3.frac (76640193067548134062520161622176666863601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e8fa909948d6499
  have hBridge2 : q11EdgeS000G017082P01AtanP1 = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab6eeff93537c81c
  have hBridge3 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge10 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276839652267423811801 : Int) * (276839652267423811801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76640193067548134062520161622176666863601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01AtanP1 * (q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (76640193067548134062520161622176666863601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76640193067548134062520161622176666863601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76640193067548134062520161622176666863601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P01AtanP1 * (q11EdgeS000G017082P01AtanDown ^ 2)) = q11EdgeS000G017082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01AtanDown ^ 2) 1 q11EdgeS000G017082P01AtanP1 q11EdgeS000G017082P01AtanP2 q11EdgeS000G017082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e28414f70e023eb7 : q11EdgeS000G017082P01AtanP3 = N3.frac (21217044398528250494405724870511253206456308134157106761155401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanP3_exact : (q11EdgeS000G017082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P01AtanP3 = N3.frac (21217044398528250494405724870511253206456308134157106761155401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e28414f70e023eb7
  have hBridge2 : q11EdgeS000G017082P01AtanP2 = N3.frac (76640193067548134062520161622176666863601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e8fa909948d6499
  have hBridge3 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge10 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76640193067548134062520161622176666863601 : Int) * (276839652267423811801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21217044398528250494405724870511253206456308134157106761155401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01AtanP2 * (q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (21217044398528250494405724870511253206456308134157106761155401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21217044398528250494405724870511253206456308134157106761155401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21217044398528250494405724870511253206456308134157106761155401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P01AtanP2 * (q11EdgeS000G017082P01AtanDown ^ 2)) = q11EdgeS000G017082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01AtanDown ^ 2) 2 q11EdgeS000G017082P01AtanP2 q11EdgeS000G017082P01AtanP3 q11EdgeS000G017082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7aba5dd73ccb7fbc : q11EdgeS000G017082P01AtanP4 = N3.frac (5873719193431053067245588921557822170867834969200852293683203909022338614338687201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanP4_exact : (q11EdgeS000G017082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P01AtanP4 = N3.frac (5873719193431053067245588921557822170867834969200852293683203909022338614338687201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aba5dd73ccb7fbc
  have hBridge2 : q11EdgeS000G017082P01AtanP3 = N3.frac (21217044398528250494405724870511253206456308134157106761155401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e28414f70e023eb7
  have hBridge3 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge10 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21217044398528250494405724870511253206456308134157106761155401 : Int) * (276839652267423811801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5873719193431053067245588921557822170867834969200852293683203909022338614338687201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01AtanP3 * (q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (5873719193431053067245588921557822170867834969200852293683203909022338614338687201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5873719193431053067245588921557822170867834969200852293683203909022338614338687201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5873719193431053067245588921557822170867834969200852293683203909022338614338687201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P01AtanP3 * (q11EdgeS000G017082P01AtanDown ^ 2)) = q11EdgeS000G017082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01AtanDown ^ 2) 3 q11EdgeS000G017082P01AtanP3 q11EdgeS000G017082P01AtanP4 q11EdgeS000G017082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7b1d10975b5f222a : q11EdgeS000G017082P01AtanP5 = N3.frac (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanP5_exact : (q11EdgeS000G017082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P01AtanP5 = N3.frac (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b1d10975b5f222a
  have hBridge2 : q11EdgeS000G017082P01AtanP4 = N3.frac (5873719193431053067245588921557822170867834969200852293683203909022338614338687201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aba5dd73ccb7fbc
  have hBridge3 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge10 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5873719193431053067245588921557822170867834969200852293683203909022338614338687201 : Int) * (276839652267423811801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01AtanP4 * (q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P01AtanP4 * (q11EdgeS000G017082P01AtanDown ^ 2)) = q11EdgeS000G017082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01AtanDown ^ 2) 4 q11EdgeS000G017082P01AtanP4 q11EdgeS000G017082P01AtanP5 q11EdgeS000G017082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd2b75a4ebb99f7a : q11EdgeS000G017082P01AtanP6 = N3.frac (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanP6_exact : (q11EdgeS000G017082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P01AtanP6 = N3.frac (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd2b75a4ebb99f7a
  have hBridge2 : q11EdgeS000G017082P01AtanP5 = N3.frac (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b1d10975b5f222a
  have hBridge3 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16638499099 : Int) * (16638499099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276839652267423811801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P01AtanDown ^ 2) = (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanDown) := pow_two q11EdgeS000G017082P01AtanDown
  have hBridge10 : (q11EdgeS000G017082P01AtanDown ^ 2) = N3.frac (276839652267423811801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1626078379025945793285828886503450956867025558828579830734555323573520185500781782367498258113631459001 : Int) * (276839652267423811801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P01AtanP5 * (q11EdgeS000G017082P01AtanDown ^ 2)) = N3.frac (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P01AtanP5 * (q11EdgeS000G017082P01AtanDown ^ 2)) = q11EdgeS000G017082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P01AtanDown ^ 2) 5 q11EdgeS000G017082P01AtanP5 q11EdgeS000G017082P01AtanP6 q11EdgeS000G017082P01AtanP5_exact hBridge19
def q11EdgeS000G017082P01AtanSeries : QI := ⟨((2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Rat) / (45045 * 2 ^ 520)), ((2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082P01AtanShifted : QI := ⟨((2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Rat) / (45045 * 2 ^ 520)), ((2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082P01AtanPositive : QI := ⟨((4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G017082P01AtanValue : QI := ⟨((427617899239 : Rat) / 274877906944), ((855235798479 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f8bd0ff461762bf8 : q11EdgeS000G017082P01AtanSeries.lo = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c477e9147abad72 : q11EdgeS000G017082P01AtanSeries.hi = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanSeries_exact : atser q11EdgeS000G017082P01AtanRatio = q11EdgeS000G017082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P01AtanRatio q11EdgeS000G017082P01AtanDown q11EdgeS000G017082P01AtanUp q11EdgeS000G017082P01AtanH0 q11EdgeS000G017082P01AtanP6 q11EdgeS000G017082P01AtanSeries
    q11EdgeS000G017082P01AtanDown_exact q11EdgeS000G017082P01AtanUp_exact q11EdgeS000G017082P01AtanH0_exact q11EdgeS000G017082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P01AtanDown = N3.frac (16638499099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P01AtanUp = N3.frac (4159624775) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082P01AtanH0 = N3.frac (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e267f609d99f81df
  have hBridge7 : q11EdgeS000G017082P01AtanP6 = N3.frac (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd2b75a4ebb99f7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16638499099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16638499099 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16638499099 : Int) * (8946812939971907041406077838392301298798843798987484328569821608112267350839656998440710981400214522019677222753661942991453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (148861539040644116393746781807214172768601092331694995113185596785166691407792749862024814068946875083031115131057626537413880105200847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanH0) = N3.frac (148861539040644116393746781807214172768601092331694995113185596785166691407792749862024814068946875083031115131057626537413880105200847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16638499099 : Int) * (450162973009119010790422478990860013242722623607450379621604186827302883007759595232993630192999103963064208216556471470801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7490036220815387979820215694518770759574168441199479271021269223460706687524710435292769211038954787397251157690323247449541643308299 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanP6) = N3.frac (7490036220815387979820215694518770759574168441199479271021269223460706687524710435292769211038954787397251157690323247449541643308299) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7490036220815387979820215694518770759574168441199479271021269223460706687524710435292769211038954787397251157690323247449541643308299 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7490036220815387979820215694518770759574168441199479271021269223460706687524710435292769211038954787397251157690323247449541643308299 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanP6) / (13 : Rat)) = N3.frac (7490036220815387979820215694518770759574168441199479271021269223460706687524710435292769211038954787397251157690323247449541643308299) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((148861539040644116393746781807214172768601092331694995113185596785166691407792749862024814068946875083031115131057626537413880105200847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7490036220815387979820215694518770759574168441199479271021269223460706687524710435292769211038954787397251157690323247449541643308299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanH0) - ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanP6) / (13 : Rat))) = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((148861539040644116393746781807214172768601092331694995113185596785166691407792749862024814068946875083031115131057626537413880105200847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7490036220815387979820215694518770759574168441199479271021269223460706687524710435292769211038954787397251157690323247449541643308299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2339513255219475498603517258197200602789659947766986555067769523278415560685162701956999171126955396424284595422702899634708659951634026654077802269243050559971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanH0) + ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanP6) / (13 : Rat))) = N3.frac (2339513255219475498603517258197200602789659947766986555067769523278415560685162701956999171126955396424284595422702899634708659951634026654077802269243050559971) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4159624775 : Int) * 1099511627776 - (16638499099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P01AtanUp - q11EdgeS000G017082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2339513255219475498603517258197200602789659947766986555067769523278415560685162701956999171126955396424284595422702899634708659951634026654077802269243050559971 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanH0) + ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P01AtanUp - q11EdgeS000G017082P01AtanDown)) = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P01AtanSeries.lo = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8bd0ff461762bf8
  have hBridge52 : q11EdgeS000G017082P01AtanSeries.hi = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c477e9147abad72
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanH0) - ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanP6) / (13 : Rat))) = q11EdgeS000G017082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanH0) + ((q11EdgeS000G017082P01AtanDown * q11EdgeS000G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P01AtanUp - q11EdgeS000G017082P01AtanDown)) = q11EdgeS000G017082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_82bf102c703914d9 : q11EdgeS000G017082P01AtanShifted.lo = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bf4489dd749968b : q11EdgeS000G017082P01AtanShifted.hi = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanShifted_exact : atanS q11EdgeS000G017082P01AtanReduced = q11EdgeS000G017082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P01AtanReduced q11EdgeS000G017082P01AtanRatio q11EdgeS000G017082P01AtanIndex q11EdgeS000G017082P01AtanSeries q11EdgeS000G017082P01AtanShifted
    q11EdgeS000G017082P01AtanIndex_exact q11EdgeS000G017082P01AtanRatio_exact q11EdgeS000G017082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P01AtanSeries.lo = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8bd0ff461762bf8
  have hBridge5 : q11EdgeS000G017082P01AtanSeries.hi = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c477e9147abad72
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P01AtanSeries.lo) = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P01AtanSeries.hi) = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P01AtanShifted.lo = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82bf102c703914d9
  have hBridge17 : q11EdgeS000G017082P01AtanShifted.hi = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf4489dd749968b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P01AtanSeries.lo) = q11EdgeS000G017082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P01AtanSeries.hi) = q11EdgeS000G017082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aebd2094619340c5 : q11EdgeS000G017082P01AtanPositive.lo = N3.frac (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce4e090d4ce5b98e : q11EdgeS000G017082P01AtanPositive.hi = N3.frac (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P01AtanPositive_exact : atanP q11EdgeS000G017082P01AtanMagnitude = q11EdgeS000G017082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P01AtanMagnitude q11EdgeS000G017082P01AtanReduced q11EdgeS000G017082P01AtanShifted q11EdgeS000G017082P01AtanPositive
    q11EdgeS000G017082P01AtanReduced_exact q11EdgeS000G017082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P01AtanMagnitude = N3.frac (1269565855706965967807) (19211866262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt7 : (1 : Int) * 19211866262500000000 < (1269565855706965967807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250353989444465967806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P01AtanShifted.lo = N3.frac (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82bf102c703914d9
  have hBridge24 : q11EdgeS000G017082P01AtanShifted.hi = N3.frac (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf4489dd749968b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2339513255360094662052501128259784650005693124009432158404113148768866285931487571932135513485274584836779591263597303747072421279959480718551343080864891537891 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P01AtanShifted.hi) = N3.frac (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2339513255219475498603465352246190352150959793672223539986405674291118048293814524561280588429610850180968016532070399678031997001111232713972976945654924047901 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P01AtanShifted.lo) = N3.frac (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P01AtanPositive.lo = N3.frac (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aebd2094619340c5
  have hBridge46 : q11EdgeS000G017082P01AtanPositive.hi = N3.frac (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce4e090d4ce5b98e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P01AtanShifted.hi) = q11EdgeS000G017082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P01AtanShifted.lo) = q11EdgeS000G017082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P01AtanValue_exact : atanI q11EdgeS000G017082P01AtanArgument = q11EdgeS000G017082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P01AtanArgument q11EdgeS000G017082P01AtanMagnitude q11EdgeS000G017082P01AtanPositive q11EdgeS000G017082P01AtanValue
    q11EdgeS000G017082P01AtanMagnitude_exact q11EdgeS000G017082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P01AtanArgument = N3.frac (1269565855706965967807) (19211866262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt7 : (0 : Int) * 19211866262500000000 ≤ (1269565855706965967807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269565855706965967807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P01AtanPositive.lo = N3.frac (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aebd2094619340c5
  have hBridge10 : q11EdgeS000G017082P01AtanPositive.hi = N3.frac (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce4e090d4ce5b98e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710471596956 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1292276910208203840303880813071475237533586630613160860626115853167343204210804266529041092285349185932110200879341655665202399643758034631805579088676665280112748749737951232 rfl
  have hInt13 : (4587651921601521408584229553052255551790746236782177087120690903872714915556569855288030250333181308934939514230950370016020444431668871612881490802414256003648708952532718057 : Int) * 1099511627776 < ((1710471596956 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1656720688445430370391001784800508838698386188667036208219381340350463732970167039965296933891057869245123612851177212307001426778430115969938091416592173119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P01AtanPositive.lo) = N3.frac (1710471596956) 1099511627776 := root129_rdn_cert (1710471596956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710471596958 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1292276926421578137009473789642044859432195323275124982452992159274632114892682343645829880199682702912568579196240419824306080880538488559519704358393996985878453218101428223 rfl
  have hInt17 : (4587651921604203506290492099639533013498493364965041505381216831553972854285915311672086091908728189214966204185050310414073064463892027323679444713410274566753977292852030999 : Int) * 1099511627776 ≤ (1710471596958 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1656720672232056073685408808229939216799777496005072086392505034243174822288288962848508145976724352264665234534278448147897745541649662042223966146874841414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G017082P01AtanPositive.hi) = N3.frac (1710471596958) 1099511627776 := root129_rup_cert (1710471596958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P01AtanValue.lo = N3.frac (427617899239) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G017082P01AtanValue.hi = N3.frac (855235798479) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710471596956 : Int) * 274877906944 = (427617899239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P01AtanPositive.lo) = q11EdgeS000G017082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710471596958 : Int) * 549755813888 = (855235798479 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P01AtanPositive.hi) = q11EdgeS000G017082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P01 : EV := ⟨⟨((-598110699803 : Rat) / 1099511627776), ((-598110699801 : Rat) / 1099511627776)⟩, ⟨((1558256347569 : Rat) / 2199023255552), ((779128173785 : Rat) / 1099511627776)⟩, ⟨((427617899239 : Rat) / 274877906944), ((855235798479 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G017082P01AtU_exact : edge q11EdgeS000G017082P01U q11EdgeS000G017082Y = q11EdgeS000G017082P01 := by
  refine q11Edge082_exact q11EdgeS000G017082P01U q11EdgeS000G017082Y q11EdgeS000G017082P01LogArgument q11EdgeS000G017082P01AtanArgument q11EdgeS000G017082P01LogValue q11EdgeS000G017082P01AtanValue q11EdgeS000G017082P01
    q11EdgeS000G017082P01LogArgument_exact q11EdgeS000G017082P01AtanArgument_exact q11EdgeS000G017082P01LogValue_exact q11EdgeS000G017082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P01U = N3.frac (1269565855706965967807) (625112612896104402500) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (625112612896104402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625112612896104402499 rfl
  have hInt18 : (0 : Int) * 625112612896104402500 ≤ (1269565855706965967807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269565855706965967807 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P01LogValue.lo = N3.frac (1558256347569) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082P01LogValue.hi = N3.frac (779128173785) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558256347569 : Int) * (2199023255552 : Int) = (1558256347569 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.lo) = N3.frac (1558256347569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779128173785 : Int) * (1099511627776 : Int) = (779128173785 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.hi) = N3.frac (779128173785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P01AtanValue.lo = N3.frac (427617899239) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G017082P01AtanValue.hi = N3.frac (855235798479) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558256347569 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640766907983 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640766907983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269565855706965967807 : Int) * (-640766907983 : Int) * (1374637173097408642324029767680000 : Int) = (-813495787842144117705900509303281 : Int) * 625112612896104402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.lo) - (1 : Rat))) = N3.frac (-813495787842144117705900509303281) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073935291482350501815648256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (427617899239 : Int) * (1073935291482350501815648256 : Int) = (51345861822692928276484375 : Int) * 250045045158441761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.lo) = N3.frac (51345861822692928276484375) (1073935291482350501815648256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073935291482350501815648256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-813495787842144117705900509303281 : Int) * 1073935291482350501815648256 + (51345861822692928276484375 : Int) * 1374637173097408642324029767680000) * (1374637173097408642324029767680000 : Int) = (-747773084709097169512000509303281 : Int) * 1374637173097408642324029767680000 * 1073935291482350501815648256 := rfl
  have hBridge57 : ((q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.lo)) = N3.frac (-747773084709097169512000509303281) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779128173785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320383453991 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320383453991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269565855706965967807 : Int) * (-320383453991 : Int) * (687318586548704321162014883840000 : Int) = (-406747893920437275925096771667737 : Int) * 625112612896104402500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.hi) - (1 : Rat))) = N3.frac (-406747893920437275925096771667737) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (855235798479 : Int) * (2147870582964701003631296512 : Int) = (102691723645505930717109375 : Int) * 250045045158441761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.hi) = N3.frac (102691723645505930717109375) (2147870582964701003631296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-406747893920437275925096771667737 : Int) * 2147870582964701003631296512 + (102691723645505930717109375 : Int) * 687318586548704321162014883840000) * (687318586548704321162014883840000 : Int) = (-373886542353875378095621771667737 : Int) * 687318586548704321162014883840000 * 2147870582964701003631296512 := rfl
  have hBridge77 : ((q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.hi)) = N3.frac (-373886542353875378095621771667737) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374637173097408642324029767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-598110699803 : Int) * 1374637173097408642324029767680000 ≤ (-747773084709097169512000509303281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928563860791689079896787799506944 rfl
  have hInt80 : (-747773084709097169512000509303281 : Int) * 1099511627776 < ((-598110699803 : Int)+1) * 1374637173097408642324029767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446073312305719562427241968173055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.lo))) = N3.frac (-598110699803) 1099511627776 := root129_rdn_cert (-598110699803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687318586548704321162014883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-598110699801 : Int)-1) * 687318586548704321162014883840000 < (-373886542353875378095621771667737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517161894829530848663633907417087 rfl
  have hInt84 : (-373886542353875378095621771667737 : Int) * 1099511627776 ≤ (-598110699801 : Int) * 687318586548704321162014883840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170156691719173472498380976422912 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.hi))) = N3.frac (-598110699801) 1099511627776 := root129_rup_cert (-598110699801 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P01.g.lo = N3.frac (-598110699803) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-598110699803 : Int) * 1099511627776 = (-598110699803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.lo))) = q11EdgeS000G017082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P01.g.hi = N3.frac (-598110699801) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-598110699801 : Int) * 1099511627776 = (-598110699801 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P01AtanValue.hi))) = q11EdgeS000G017082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P01.l.lo = N3.frac (1558256347569) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558256347569 : Int) * 2199023255552 = (1558256347569 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.lo) = q11EdgeS000G017082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P01.l.hi = N3.frac (779128173785) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779128173785 : Int) * 1099511627776 = (779128173785 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P01LogValue.hi) = q11EdgeS000G017082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P01.a.lo = N3.frac (427617899239) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (427617899239 : Int) * 274877906944 = (427617899239 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G017082P01AtanValue.lo = q11EdgeS000G017082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P01.a.hi = N3.frac (855235798479) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855235798479 : Int) * 549755813888 = (855235798479 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G017082P01AtanValue.hi = q11EdgeS000G017082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P01_exact : edge (q11EdgeS000G017082X - pinnedEdge 1) q11EdgeS000G017082Y = q11EdgeS000G017082P01 := by
  rw [q11EdgeS000G017082P01U_exact]
  exact q11EdgeS000G017082P01AtU_exact

end Li2Lean.P0.Q11Data
end
