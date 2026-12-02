/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082P06U : Rat := ((784816981668025329 : Rat) / 1054187765894605000)
def q11EdgeS004G035082P06LogArgument : Rat := ((1734150927626929980711506338185558241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082P06AtanArgument : Rat := ((784816981668025329 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082P06U_exact : q11EdgeS004G035082X - pinnedEdge 6 = q11EdgeS004G035082P06U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (32 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (784816981668025329 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 6) = N3.frac (784816981668025329) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P06U = N3.frac (784816981668025329) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (784816981668025329 : Int) * 1054187765894605000 = (784816981668025329 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 6) = q11EdgeS004G035082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P06LogArgument_exact : q11EdgeS004G035082P06U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P06LogArgument := by
  have hBridge1 : q11EdgeS004G035082P06U = N3.frac (784816981668025329) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (784816981668025329 : Int) * (784816981668025329 : Int) * (1111311845761858516815968106025000000 : Int) = (615937694714509605320881338185558241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082P06U * q11EdgeS004G035082P06U) = N3.frac (615937694714509605320881338185558241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06U ^ 2) = (q11EdgeS004G035082P06U * q11EdgeS004G035082P06U) := pow_two q11EdgeS004G035082P06U
  have hBridge8 : (q11EdgeS004G035082P06U ^ 2) = N3.frac (615937694714509605320881338185558241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((615937694714509605320881338185558241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (1734150927626929980711506338185558241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P06U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (1734150927626929980711506338185558241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P06LogArgument = N3.frac (1734150927626929980711506338185558241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1734150927626929980711506338185558241 : Int) * 1111311845761858516815968106025000000 = (1734150927626929980711506338185558241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082P06U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P06AtanArgument_exact : q11EdgeS004G035082P06U / q11EdgeS004G035082Y = q11EdgeS004G035082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P06U = N3.frac (784816981668025329) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (784816981668025329 : Int) * 210837553178921 * (1057456019375000000 : Int) = (784816981668025329 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P06U / q11EdgeS004G035082Y) = N3.frac (784816981668025329) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P06AtanArgument = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784816981668025329 : Int) * 1057456019375000000 = (784816981668025329 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082P06U / q11EdgeS004G035082Y) = q11EdgeS004G035082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P06LogK : Int := 1
def q11EdgeS004G035082P06LogDown : Rat := ((428934307799 : Rat) / 549755813888)
def q11EdgeS004G035082P06LogUp : Rat := ((857868615599 : Rat) / 1099511627776)
def q11EdgeS004G035082P06LogY : Rat := ((-120821506089 : Rat) / 978690121687)
theorem q11EdgeS004G035082P06LogK_exact : logRed q11EdgeS004G035082P06LogArgument = q11EdgeS004G035082P06LogK := by
  have hBridge1 : q11EdgeS004G035082P06LogArgument = N3.frac (1734150927626929980711506338185558241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (134024684826122303558432700239475361 : Int) * 1734150927626929980711506338185558241 + (-209139345002475275886840900639488190 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P06LogArgument.num = (1734150927626929980711506338185558241 : Int) ∧ q11EdgeS004G035082P06LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (134024684826122303558432700239475361) (-209139345002475275886840900639488190) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1734150927626929980711506338185558241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1734150927626929980711506338185558241 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1734150927626929980711506338185558241 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2222623691523717033631936212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734150927626929980711506338185558241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (1734150927626929980711506338185558241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P06LogArgument / pow2z (1 : Int)) = N3.frac (1734150927626929980711506338185558241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2222623691523717033631936212050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222623691523717033631936212049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1734150927626929980711506338185558241 : Int) * 3 ≤ (4 : Int) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3688041983214078192393225833643325277 rfl
  have hBridge42 : (q11EdgeS004G035082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2222623691523717033631936212050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222623691523717033631936212049999999 rfl
  have hInt45 : (2 : Int) * 2222623691523717033631936212050000000 ≤ (1734150927626929980711506338185558241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757205399833355874870646590456674723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1734150927626929980711506338185558241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G035082P06LogDown_exact : rdn (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK) = q11EdgeS004G035082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogArgument = N3.frac (1734150927626929980711506338185558241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2222623691523717033631936212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1734150927626929980711506338185558241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (1734150927626929980711506338185558241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK) = N3.frac (1734150927626929980711506338185558241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222623691523717033631936212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (857868615598 : Int) * 2222623691523717033631936212050000000 ≤ (1734150927626929980711506338185558241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1578813120764292439766622341261302016 rfl
  have hInt18 : (1734150927626929980711506338185558241 : Int) * 1099511627776 < ((857868615598 : Int)+1) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643810570759424593865313870788697983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK)) = N3.frac (857868615598) 1099511627776 := root129_rdn_cert (857868615598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P06LogDown = N3.frac (428934307799) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (857868615598 : Int) * 549755813888 = (428934307799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK)) = q11EdgeS004G035082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P06LogUp_exact : rup (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK) = q11EdgeS004G035082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogArgument = N3.frac (1734150927626929980711506338185558241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2222623691523717033631936212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1734150927626929980711506338185558241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (1734150927626929980711506338185558241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK) = N3.frac (1734150927626929980711506338185558241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222623691523717033631936212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((857868615599 : Int)-1) * 2222623691523717033631936212050000000 < (1734150927626929980711506338185558241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578813120764292439766622341261302015 rfl
  have hInt18 : (1734150927626929980711506338185558241 : Int) * 1099511627776 ≤ (857868615599 : Int) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643810570759424593865313870788697984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK)) = N3.frac (857868615599) 1099511627776 := root129_rup_cert (857868615599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P06LogUp = N3.frac (857868615599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (857868615599 : Int) * 1099511627776 = (857868615599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P06LogArgument / pow2z q11EdgeS004G035082P06LogK)) = q11EdgeS004G035082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P06LogY_exact : logCoordinate q11EdgeS004G035082P06LogDown = q11EdgeS004G035082P06LogY := by
  have hBridge1 : q11EdgeS004G035082P06LogDown = N3.frac (428934307799) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((428934307799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-120821506089 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P06LogDown - (1 : Rat)) = N3.frac (-120821506089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((428934307799 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (978690121687 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P06LogDown + (1 : Rat)) = N3.frac (978690121687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-120821506089 : Int) * 549755813888 * (978690121687 : Int) = (-120821506089 : Int) * 549755813888 * (978690121687 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P06LogDown - (1 : Rat)) / (q11EdgeS004G035082P06LogDown + (1 : Rat))) = N3.frac (-120821506089) (978690121687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P06LogDown = ((q11EdgeS004G035082P06LogDown - (1 : Rat)) / (q11EdgeS004G035082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P06LogDown = N3.frac (-120821506089) (978690121687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt23 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-120821506089 : Int) * 978690121687 = (-120821506089 : Int) * 978690121687 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P06LogDown = q11EdgeS004G035082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P06LogH0 : Rat := ((311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148 : Rat) / 310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865)
def q11EdgeS004G035082P06LogH1 : Rat := ((327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369 : Rat) / 972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755)
def q11EdgeS004G035082P06LogH2 : Rat := ((68410108621143116749994701029004178897446017240783799377479090096940918368 : Rat) / 338323339138107676016244585588143724088725583556024131000469930190620860465)
def q11EdgeS004G035082P06LogH3 : Rat := ((10213031253201050061674023200991985119572613701655 : Rat) / 70643392069539803745906888858924035532874328149997)
def q11EdgeS004G035082P06LogH4 : Rat := ((10667558424167391921668948 : Rat) / 94825601074483771904870931)
def q11EdgeS004G035082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P06LogP1 : Rat := ((14597836333614264075921 : Rat) / 957834354287714867725969)
def q11EdgeS004G035082P06LogP2 : Rat := ((213096825622988739780449808830353080051998241 : Rat) / 917446650253763685011777777388623838089276988961)
def q11EdgeS004G035082P06LogP3 : Rat := ((3110752583657128110289936315802058759444415392296187091137382454961 : Rat) / 878761919839240716925310611917256426204482035210452288312908909586028209)
def q11EdgeS004G035082P06LogP4 : Rat := ((45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081 : Rat) / 841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521)
def q11EdgeS004G035082P06LogP5 : Rat := ((662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601 : Rat) / 806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849)
def q11EdgeS004G035082P06LogP6 : Rat := ((9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521 : Rat) / 772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681)
theorem q11EdgeS004G035082P06LogH6_exact : hsum (q11EdgeS004G035082P06LogY ^ 2) 6 0 = q11EdgeS004G035082P06LogH6 := by
  have hBridge1 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt2 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge6 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge8 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P06LogH5_exact : hsum (q11EdgeS004G035082P06LogY ^ 2) 5 1 = q11EdgeS004G035082P06LogH5 := by
  have hBridge1 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt2 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge6 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge8 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14597836333614264075921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 957834354287714867725969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH6)) = q11EdgeS004G035082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 5 0 q11EdgeS004G035082P06LogH6 q11EdgeS004G035082P06LogH5 q11EdgeS004G035082P06LogH6_exact hBridge32
theorem q11EdgeS004G035082P06LogH4_exact : hsum (q11EdgeS004G035082P06LogY ^ 2) 4 2 = q11EdgeS004G035082P06LogH4 := by
  have hBridge1 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt2 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge6 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge8 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogH4 = N3.frac (10667558424167391921668948) (94825601074483771904870931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10536177897164863544985659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14597836333614264075921 : Int) * (1 : Int) * (10536177897164863544985659 : Int) = (14597836333614264075921 : Int) * 957834354287714867725969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH5) = N3.frac (14597836333614264075921) (10536177897164863544985659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10536177897164863544985659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94825601074483771904870931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10536177897164863544985659 + (14597836333614264075921 : Int) * 9) * (94825601074483771904870931 : Int) = (10667558424167391921668948 : Int) * 9 * 10536177897164863544985659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH5)) = N3.frac (10667558424167391921668948) (94825601074483771904870931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94825601074483771904870931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94825601074483771904870931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10667558424167391921668948 : Int) * 94825601074483771904870931 = (10667558424167391921668948 : Int) * 94825601074483771904870931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH5)) = q11EdgeS004G035082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 4 1 q11EdgeS004G035082P06LogH5 q11EdgeS004G035082P06LogH4 q11EdgeS004G035082P06LogH5_exact hBridge32
theorem q11EdgeS004G035082P06LogH3_exact : hsum (q11EdgeS004G035082P06LogY ^ 2) 3 3 = q11EdgeS004G035082P06LogH3 := by
  have hBridge1 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt2 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge6 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge8 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogH3 = N3.frac (10213031253201050061674023200991985119572613701655) (70643392069539803745906888858924035532874328149997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P06LogH4 = N3.frac (10667558424167391921668948) (94825601074483771904870931) := rfl
  have hInt19 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94825601074483771904870931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10091913152791400535129555551274862218982046878571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14597836333614264075921 : Int) * (10667558424167391921668948 : Int) * (10091913152791400535129555551274862218982046878571 : Int) = (17302585772807075220638235673874700084366689012 : Int) * 957834354287714867725969 * 94825601074483771904870931 := rfl
  have hBridge23 : ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH4) = N3.frac (17302585772807075220638235673874700084366689012) (10091913152791400535129555551274862218982046878571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10091913152791400535129555551274862218982046878571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70643392069539803745906888858924035532874328149997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10091913152791400535129555551274862218982046878571 + (17302585772807075220638235673874700084366689012 : Int) * 7) * (70643392069539803745906888858924035532874328149997 : Int) = (10213031253201050061674023200991985119572613701655 : Int) * 7 * 10091913152791400535129555551274862218982046878571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH4)) = N3.frac (10213031253201050061674023200991985119572613701655) (70643392069539803745906888858924035532874328149997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70643392069539803745906888858924035532874328149997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70643392069539803745906888858924035532874328149997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10213031253201050061674023200991985119572613701655 : Int) * 70643392069539803745906888858924035532874328149997 = (10213031253201050061674023200991985119572613701655 : Int) * 70643392069539803745906888858924035532874328149997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH4)) = q11EdgeS004G035082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 3 2 q11EdgeS004G035082P06LogH4 q11EdgeS004G035082P06LogH3 q11EdgeS004G035082P06LogH4_exact hBridge32
theorem q11EdgeS004G035082P06LogH2_exact : hsum (q11EdgeS004G035082P06LogY ^ 2) 2 4 = q11EdgeS004G035082P06LogH2 := by
  have hBridge1 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt2 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge6 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge8 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogH2 = N3.frac (68410108621143116749994701029004178897446017240783799377479090096940918368) (338323339138107676016244585588143724088725583556024131000469930190620860465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P06LogH3 = N3.frac (10213031253201050061674023200991985119572613701655) (70643392069539803745906888858924035532874328149997) := rfl
  have hInt19 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70643392069539803745906888858924035532874328149997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67664667827621535203248917117628744817745116711204826200093986038124172093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14597836333614264075921 : Int) * (10213031253201050061674023200991985119572613701655 : Int) * (67664667827621535203248917117628744817745116711204826200093986038124172093 : Int) = (149088158704316309349156782275086815940180105915794635477020811763349255 : Int) * 957834354287714867725969 * 70643392069539803745906888858924035532874328149997 := rfl
  have hBridge23 : ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH3) = N3.frac (149088158704316309349156782275086815940180105915794635477020811763349255) (67664667827621535203248917117628744817745116711204826200093986038124172093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67664667827621535203248917117628744817745116711204826200093986038124172093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338323339138107676016244585588143724088725583556024131000469930190620860465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67664667827621535203248917117628744817745116711204826200093986038124172093 + (149088158704316309349156782275086815940180105915794635477020811763349255 : Int) * 5) * (338323339138107676016244585588143724088725583556024131000469930190620860465 : Int) = (68410108621143116749994701029004178897446017240783799377479090096940918368 : Int) * 5 * 67664667827621535203248917117628744817745116711204826200093986038124172093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH3)) = N3.frac (68410108621143116749994701029004178897446017240783799377479090096940918368) (338323339138107676016244585588143724088725583556024131000469930190620860465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338323339138107676016244585588143724088725583556024131000469930190620860465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338323339138107676016244585588143724088725583556024131000469930190620860465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68410108621143116749994701029004178897446017240783799377479090096940918368 : Int) * 338323339138107676016244585588143724088725583556024131000469930190620860465 = (68410108621143116749994701029004178897446017240783799377479090096940918368 : Int) * 338323339138107676016244585588143724088725583556024131000469930190620860465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH3)) = q11EdgeS004G035082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 2 3 q11EdgeS004G035082P06LogH3 q11EdgeS004G035082P06LogH2 q11EdgeS004G035082P06LogH3_exact hBridge32
theorem q11EdgeS004G035082P06LogH1_exact : hsum (q11EdgeS004G035082P06LogY ^ 2) 1 5 = q11EdgeS004G035082P06LogH1 := by
  have hBridge1 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt2 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge6 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge8 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogH1 = N3.frac (327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369) (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P06LogH2 = N3.frac (68410108621143116749994701029004178897446017240783799377479090096940918368) (338323339138107676016244585588143724088725583556024131000469930190620860465) := rfl
  have hInt19 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338323339138107676016244585588143724088725583556024131000469930190620860465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324057717083812937408189726970263146253478661916568885030533382348732494002991334876667868605915585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14597836333614264075921 : Int) * (68410108621143116749994701029004178897446017240783799377479090096940918368 : Int) * (324057717083812937408189726970263146253478661916568885030533382348732494002991334876667868605915585 : Int) = (998639569216221393841755236331795001327197271152945202357738938043259278643674780074252615416928 : Int) * 957834354287714867725969 * 338323339138107676016244585588143724088725583556024131000469930190620860465 := rfl
  have hBridge23 : ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH2) = N3.frac (998639569216221393841755236331795001327197271152945202357738938043259278643674780074252615416928) (324057717083812937408189726970263146253478661916568885030533382348732494002991334876667868605915585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324057717083812937408189726970263146253478661916568885030533382348732494002991334876667868605915585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324057717083812937408189726970263146253478661916568885030533382348732494002991334876667868605915585 + (998639569216221393841755236331795001327197271152945202357738938043259278643674780074252615416928 : Int) * 3) * (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 : Int) = (327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369 : Int) * 3 * 324057717083812937408189726970263146253478661916568885030533382348732494002991334876667868605915585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH2)) = N3.frac (327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369) (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369 : Int) * 972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 = (327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369 : Int) * 972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH2)) = q11EdgeS004G035082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 1 4 q11EdgeS004G035082P06LogH2 q11EdgeS004G035082P06LogH1 q11EdgeS004G035082P06LogH2_exact hBridge32
theorem q11EdgeS004G035082P06LogH0_exact : hsum (q11EdgeS004G035082P06LogY ^ 2) 0 6 = q11EdgeS004G035082P06LogH0 := by
  have hBridge1 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt2 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge6 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge8 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P06LogH0 = N3.frac (311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148) (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P06LogH1 = N3.frac (327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369) (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755) := rfl
  have hInt19 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14597836333614264075921 : Int) * (327053635791461601589714992679258531257460253730027720637606599162862271838922359216890626452166369 : Int) * (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) = (1591425149199081559408919177136856715882084496949972316771896403549123871560350194844977919485131215273817216787446300283 : Int) * 957834354287714867725969 * 972173151251438812224569180910789438760435985749706655091600147046197482008974004630003605817746755 := rfl
  have hBridge23 : ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH1) = N3.frac (1591425149199081559408919177136856715882084496949972316771896403549123871560350194844977919485131215273817216787446300283) (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 + (1591425149199081559408919177136856715882084496949972316771896403549123871560350194844977919485131215273817216787446300283 : Int) * 1) * (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) = (311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148 : Int) * 1 * 310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH1)) = N3.frac (311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148) (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148 : Int) * 310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 = (311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148 : Int) * 310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P06LogY ^ 2) * q11EdgeS004G035082P06LogH1)) = q11EdgeS004G035082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 0 5 q11EdgeS004G035082P06LogH1 q11EdgeS004G035082P06LogH0 q11EdgeS004G035082P06LogH1_exact hBridge32
theorem q11EdgeS004G035082P06LogP0_exact : (q11EdgeS004G035082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P06LogP0 := by
  have hBridge1 : q11EdgeS004G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P06LogP1_exact : (q11EdgeS004G035082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P06LogP1 := by
  have hBridge1 : q11EdgeS004G035082P06LogP1 = N3.frac (14597836333614264075921) (957834354287714867725969) := rfl
  have hBridge2 : q11EdgeS004G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt4 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge8 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge10 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14597836333614264075921 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 1 * 957834354287714867725969 := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogP0 * (q11EdgeS004G035082P06LogY ^ 2)) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14597836333614264075921 : Int) * 957834354287714867725969 = (14597836333614264075921 : Int) * 957834354287714867725969 := rfl
  have hBridge19 : (q11EdgeS004G035082P06LogP0 * (q11EdgeS004G035082P06LogY ^ 2)) = q11EdgeS004G035082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 0 q11EdgeS004G035082P06LogP0 q11EdgeS004G035082P06LogP1 q11EdgeS004G035082P06LogP0_exact hBridge19
theorem q11EdgeS004G035082P06LogP2_exact : (q11EdgeS004G035082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P06LogP2 := by
  have hBridge1 : q11EdgeS004G035082P06LogP2 = N3.frac (213096825622988739780449808830353080051998241) (917446650253763685011777777388623838089276988961) := rfl
  have hBridge2 : q11EdgeS004G035082P06LogP1 = N3.frac (14597836333614264075921) (957834354287714867725969) := rfl
  have hBridge3 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt4 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge8 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge10 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge9.trans hBridge8
  have hInt11 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917446650253763685011777777388623838089276988961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14597836333614264075921 : Int) * (14597836333614264075921 : Int) * (917446650253763685011777777388623838089276988961 : Int) = (213096825622988739780449808830353080051998241 : Int) * 957834354287714867725969 * 957834354287714867725969 := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogP1 * (q11EdgeS004G035082P06LogY ^ 2)) = N3.frac (213096825622988739780449808830353080051998241) (917446650253763685011777777388623838089276988961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917446650253763685011777777388623838089276988961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917446650253763685011777777388623838089276988961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213096825622988739780449808830353080051998241 : Int) * 917446650253763685011777777388623838089276988961 = (213096825622988739780449808830353080051998241 : Int) * 917446650253763685011777777388623838089276988961 := rfl
  have hBridge19 : (q11EdgeS004G035082P06LogP1 * (q11EdgeS004G035082P06LogY ^ 2)) = q11EdgeS004G035082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 1 q11EdgeS004G035082P06LogP1 q11EdgeS004G035082P06LogP2 q11EdgeS004G035082P06LogP1_exact hBridge19
theorem q11EdgeS004G035082P06LogP3_exact : (q11EdgeS004G035082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P06LogP3 := by
  have hBridge1 : q11EdgeS004G035082P06LogP3 = N3.frac (3110752583657128110289936315802058759444415392296187091137382454961) (878761919839240716925310611917256426204482035210452288312908909586028209) := rfl
  have hBridge2 : q11EdgeS004G035082P06LogP2 = N3.frac (213096825622988739780449808830353080051998241) (917446650253763685011777777388623838089276988961) := rfl
  have hBridge3 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt4 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge8 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge10 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge9.trans hBridge8
  have hInt11 : (917446650253763685011777777388623838089276988961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878761919839240716925310611917256426204482035210452288312908909586028209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213096825622988739780449808830353080051998241 : Int) * (14597836333614264075921 : Int) * (878761919839240716925310611917256426204482035210452288312908909586028209 : Int) = (3110752583657128110289936315802058759444415392296187091137382454961 : Int) * 917446650253763685011777777388623838089276988961 * 957834354287714867725969 := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogP2 * (q11EdgeS004G035082P06LogY ^ 2)) = N3.frac (3110752583657128110289936315802058759444415392296187091137382454961) (878761919839240716925310611917256426204482035210452288312908909586028209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878761919839240716925310611917256426204482035210452288312908909586028209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878761919839240716925310611917256426204482035210452288312908909586028209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3110752583657128110289936315802058759444415392296187091137382454961 : Int) * 878761919839240716925310611917256426204482035210452288312908909586028209 = (3110752583657128110289936315802058759444415392296187091137382454961 : Int) * 878761919839240716925310611917256426204482035210452288312908909586028209 := rfl
  have hBridge19 : (q11EdgeS004G035082P06LogP2 * (q11EdgeS004G035082P06LogY ^ 2)) = q11EdgeS004G035082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 2 q11EdgeS004G035082P06LogP2 q11EdgeS004G035082P06LogP3 q11EdgeS004G035082P06LogP2_exact hBridge19
theorem q11EdgeS004G035082P06LogP4_exact : (q11EdgeS004G035082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P06LogP4 := by
  have hBridge1 : q11EdgeS004G035082P06LogP4 = N3.frac (45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081) (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521) := rfl
  have hBridge2 : q11EdgeS004G035082P06LogP3 = N3.frac (3110752583657128110289936315802058759444415392296187091137382454961) (878761919839240716925310611917256426204482035210452288312908909586028209) := rfl
  have hBridge3 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt4 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge8 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge10 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge9.trans hBridge8
  have hInt11 : (878761919839240716925310611917256426204482035210452288312908909586028209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3110752583657128110289936315802058759444415392296187091137382454961 : Int) * (14597836333614264075921 : Int) * (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 : Int) = (45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081 : Int) * 878761919839240716925310611917256426204482035210452288312908909586028209 * 957834354287714867725969 := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogP3 * (q11EdgeS004G035082P06LogY ^ 2)) = N3.frac (45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081) (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081 : Int) * 841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 = (45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081 : Int) * 841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 := rfl
  have hBridge19 : (q11EdgeS004G035082P06LogP3 * (q11EdgeS004G035082P06LogY ^ 2)) = q11EdgeS004G035082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 3 q11EdgeS004G035082P06LogP3 q11EdgeS004G035082P06LogP4 q11EdgeS004G035082P06LogP3_exact hBridge19
theorem q11EdgeS004G035082P06LogP5_exact : (q11EdgeS004G035082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P06LogP5 := by
  have hBridge1 : q11EdgeS004G035082P06LogP5 = N3.frac (662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601) (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849) := rfl
  have hBridge2 : q11EdgeS004G035082P06LogP4 = N3.frac (45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081) (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521) := rfl
  have hBridge3 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt4 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge8 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge10 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge9.trans hBridge8
  have hInt11 : (841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45410257090594470304045072560443416097230684761425195668683749961415655140568377067094081 : Int) * (14597836333614264075921 : Int) * (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 : Int) = (662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601 : Int) * 841708356061851785475817472650034146112931589393685415663723071035668815592185285393942515859521 * 957834354287714867725969 := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogP4 * (q11EdgeS004G035082P06LogY ^ 2)) = N3.frac (662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601) (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601 : Int) * 806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 = (662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601 : Int) * 806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 := rfl
  have hBridge19 : (q11EdgeS004G035082P06LogP4 * (q11EdgeS004G035082P06LogY ^ 2)) = q11EdgeS004G035082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 4 q11EdgeS004G035082P06LogP4 q11EdgeS004G035082P06LogP5 q11EdgeS004G035082P06LogP4_exact hBridge19
theorem q11EdgeS004G035082P06LogP6_exact : (q11EdgeS004G035082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P06LogP6 := by
  have hBridge1 : q11EdgeS004G035082P06LogP6 = N3.frac (9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521) (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681) := rfl
  have hBridge2 : q11EdgeS004G035082P06LogP5 = N3.frac (662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601) (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849) := rfl
  have hBridge3 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hInt4 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge8 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge10 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge9.trans hBridge8
  have hInt11 : (806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (662891500875844720782367767374328960499465319099776061056088779637831434074425283830774001848878206882233723601 : Int) * (14597836333614264075921 : Int) * (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 : Int) = (9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521 : Int) * 806217179727077797313154715311411959129895886669707240033445312008418158572522299974459135204557424792756529494727600849 * 957834354287714867725969 := rfl
  have hBridge15 : (q11EdgeS004G035082P06LogP5 * (q11EdgeS004G035082P06LogY ^ 2)) = N3.frac (9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521) (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521 : Int) * 772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 = (9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521 : Int) * 772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 := rfl
  have hBridge19 : (q11EdgeS004G035082P06LogP5 * (q11EdgeS004G035082P06LogY ^ 2)) = q11EdgeS004G035082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06LogY ^ 2) 5 q11EdgeS004G035082P06LogP5 q11EdgeS004G035082P06LogP6 q11EdgeS004G035082P06LogP5_exact hBridge19
def q11EdgeS004G035082P06LogPositive : QI := ⟨((244628557663 : Rat) / 549755813888), ((61157139417 : Rat) / 137438953472)⟩
theorem q11EdgeS004G035082P06LogPositive_exact : logPos q11EdgeS004G035082P06LogArgument q11EdgeS004G035082P06LogK = q11EdgeS004G035082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P06LogArgument q11EdgeS004G035082P06LogK q11EdgeS004G035082P06LogDown q11EdgeS004G035082P06LogUp q11EdgeS004G035082P06LogY q11EdgeS004G035082P06LogH0 q11EdgeS004G035082P06LogP6 q11EdgeS004G035082P06LogPositive
    q11EdgeS004G035082P06LogDown_exact q11EdgeS004G035082P06LogUp_exact q11EdgeS004G035082P06LogY_exact q11EdgeS004G035082P06LogH0_exact q11EdgeS004G035082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P06LogDown = N3.frac (428934307799) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G035082P06LogUp = N3.frac (857868615599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082P06LogY = N3.frac (-120821506089) (978690121687) := rfl
  have hBridge7 : q11EdgeS004G035082P06LogH0 = N3.frac (311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148) (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865) := rfl
  have hBridge8 : q11EdgeS004G035082P06LogP6 = N3.frac (9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521) (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (428934307799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428934307798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (978690121687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 978690121686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-120821506089 : Int) * 1 < (0 : Int) * 978690121687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120821506088 rfl
  have hBridge16 : q11EdgeS004G035082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082P06LogY) = N3.frac (120821506089) (978690121687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-120821506089) (978690121687))
  have hInt18 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-120821506089 : Int) * (311985039344124033524973484572030460980892000864787259729648341526790114921981435685011744973239739760485081072257572627148 : Int) * (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 : Int) = (-37694502330792986482908823999783125900496319795136287167115331589607823426671189791561608431320800359528223624365426960147321808704172 : Int) * 978690121687 * 310393614194924951965564565394893604265009916367837287412876445123240991050421085490166767053754608545211263855470126326865 := rfl
  have hBridge22 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0) = N3.frac (-37694502330792986482908823999783125900496319795136287167115331589607823426671189791561608431320800359528223624365426960147321808704172) (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37694502330792986482908823999783125900496319795136287167115331589607823426671189791561608431320800359528223624365426960147321808704172 : Int) * (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 : Int) = (-75389004661585972965817647999566251800992639590272574334230663179215646853342379583123216862641600719056447248730853920294643617408344 : Int) * 1 * 303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) = N3.frac (-75389004661585972965817647999566251800992639590272574334230663179215646853342379583123216862641600719056447248730853920294643617408344) (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (755766544003392945407433864959622332650892384576480992167318660882815925220954513036665835842362032361217303588775838324173670609256265290226866223314057847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120821506089 : Int) * (9676781636729497822324473899906738711849784733646822411099610472013421939235908761302803226612831998905254419821548155833111193511521 : Int) * (755766544003392945407433864959622332650892384576480992167318660882815925220954513036665835842362032361217303588775838324173670609256265290226866223314057847 : Int) = (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369 : Int) * 978690121687 * 772222511759548127520768446944254390404937599618714104941151307266792138314297252434147767820476973904745915501292154531501560386257023743747681 := rfl
  have hBridge32 : ((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) = N3.frac (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369) (755766544003392945407433864959622332650892384576480992167318660882815925220954513036665835842362032361217303588775838324173670609256265290226866223314057847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (978690121687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-120821506089 : Int) * (-120821506089 : Int) * (957834354287714867725969 : Int) = (14597836333614264075921 : Int) * 978690121687 * 978690121687 := rfl
  have hBridge37 : (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) = N3.frac (14597836333614264075921) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082P06LogY ^ 2) = (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogY) := pow_two q11EdgeS004G035082P06LogY
  have hBridge39 : (q11EdgeS004G035082P06LogY ^ 2) = N3.frac (14597836333614264075921) (957834354287714867725969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 957834354287714867725969 - (14597836333614264075921 : Int) * 1) * (957834354287714867725969 : Int) = (943236517954100603650048 : Int) * 1 * 957834354287714867725969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2)) = N3.frac (943236517954100603650048) (957834354287714867725969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (755766544003392945407433864959622332650892384576480992167318660882815925220954513036665835842362032361217303588775838324173670609256265290226866223314057847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (957834354287714867725969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (744248314085666641915198866979074160087894380366673831991296559561582289798164974656784221068781510352339087544194109803689445804799723940202844245536538624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (943236517954100603650048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369 : Int) * 957834354287714867725969 * (744248314085666641915198866979074160087894380366673831991296559561582289798164974656784221068781510352339087544194109803689445804799723940202844245536538624 : Int) = (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369 : Int) * 755766544003392945407433864959622332650892384576480992167318660882815925220954513036665835842362032361217303588775838324173670609256265290226866223314057847 * (943236517954100603650048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))) = N3.frac (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369) (744248314085666641915198866979074160087894380366673831991296559561582289798164974656784221068781510352339087544194109803689445804799723940202844245536538624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (744248314085666641915198866979074160087894380366673831991296559561582289798164974656784221068781510352339087544194109803689445804799723940202844245536538624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369 : Int) * (372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 : Int) = (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369 : Int) * 1 * 744248314085666641915198866979074160087894380366673831991296559561582289798164974656784221068781510352339087544194109803689445804799723940202844245536538624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2)))) = N3.frac (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369) (372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G035082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G035082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((857868615599 : Int) * 549755813888 - (428934307799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G035082P06LogUp - q11EdgeS004G035082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (857868615598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428934307799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (857868615598 : Int) = (1 : Int) * 1099511627776 * (428934307799 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082P06LogUp - q11EdgeS004G035082P06LogDown) / q11EdgeS004G035082P06LogDown) = N3.frac (1) (857868615598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75389004661585972965817647999566251800992639590272574334230663179215646853342379583123216862641600719056447248730853920294643617408344 : Int) * 372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 - (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369 : Int) * 303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255) * (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) = (-35554831124960033728870682917529489014633556658187251140327976836286906305937608559129052645682304047104383446032767365457906582300085083258317923260608877321 : Int) * 303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 * 372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) = N3.frac (-35554831124960033728870682917529489014633556658187251140327976836286906305937608559129052645682304047104383446032767365457906582300085083258317923260608877321) (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35554831124960033728870682917529489014633556658187251140327976836286906305937608559129052645682304047104383446032767365457906582300085083258317923260608877321 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120) * (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 : Int) = (6079753954882351450755392935964622185587975244293995090056257572324052396942822393349069603730987410003689089321327607795669025967054588231782671953218957869619451235915079 : Int) * 143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) + ((q11EdgeS004G035082P06LogK : Rat) * L2.lo)) = N3.frac (6079753954882351450755392935964622185587975244293995090056257572324052396942822393349069603730987410003689089321327607795669025967054588231782671953218957869619451235915079) (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75389004661585972965817647999566251800992639590272574334230663179215646853342379583123216862641600719056447248730853920294643617408344 : Int) * 372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 + (1169163331444036407185888663431303607805890782649648797118173247829897822921117538411195087616971128201265238218563342803396964934666291793151369 : Int) * 303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255) * (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) = (-35554831124059777963658774883996354743791452880176715237687747262505912905108587235479792141105683829639315677317793132029612808341469420258624878579882323191 : Int) * 303779164047298831777011014339983690766540577246300367871124041488360703242963090110961943289762480307349861863833122715432769187221255 * 372124157042833320957599433489537080043947190183336915995648279780791144899082487328392110534390755176169543772097054901844722902399861970101422122768269312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) = N3.frac (-35554831124059777963658774883996354743791452880176715237687747262505912905108587235479792141105683829639315677317793132029612808341469420258624878579882323191) (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (857868615598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-35554831124059777963658774883996354743791452880176715237687747262505912905108587235479792141105683829639315677317793132029612808341469420258624878579882323191 : Int) * 857868615598 + (1 : Int) * 143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120) * (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) = (-35554831123892773602085735846604832456275034707118709612045530069930009301786749618189540926492988462275458204738220436332296857331634097615958409288224533751 : Int) * 143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 * 857868615598 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) + ((q11EdgeS004G035082P06LogUp - q11EdgeS004G035082P06LogDown) / q11EdgeS004G035082P06LogDown)) = N3.frac (-35554831123892773602085735846604832456275034707118709612045530069930009301786749618189540926492988462275458204738220436332296857331634097615958409288224533751) (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-35554831123892773602085735846604832456275034707118709612045530069930009301786749618189540926492988462275458204738220436332296857331634097615958409288224533751 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120) * (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 : Int) = (6079753954984133307952984228478102122848335745865842367134825690855993020875582968515306129264230812718452368649701265963358826164723460281073303465842581758444776965024441 : Int) * 143267800461490828568675781893471775816919668220584712658324587715604590786146757621430962555740440742825274352257366137210218317423946858489047517265783685120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) + ((q11EdgeS004G035082P06LogUp - q11EdgeS004G035082P06LogDown) / q11EdgeS004G035082P06LogDown)) + ((q11EdgeS004G035082P06LogK : Rat) * L2.hi)) = N3.frac (6079753954984133307952984228478102122848335745865842367134825690855993020875582968515306129264230812718452368649701265963358826164723460281073303465842581758444776965024441) (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (489257115326 : Int) * 13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 ≤ (6079753954882351450755392935964622185587975244293995090056257572324052396942822393349069603730987410003689089321327607795669025967054588231782671953218957869619451235915079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12771269335074157912899678366927873234888648544597259200312639324943700046778248992033544159634076672123932163943974377550926476929663580461854600823136006072843504193634304 rfl
  have hInt115 : (6079753954882351450755392935964622185587975244293995090056257572324052396942822393349069603730987410003689089321327607795669025967054588231782671953218957869619451235915079 : Int) * 1099511627776 < ((489257115326 : Int)+1) * 13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891812831739771508398900075976768471284262929686408617597038916366857393612028643677263884393293851598265783773441063696080732602496878912482358754975993927156495806365695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) + ((q11EdgeS004G035082P06LogK : Rat) * L2.lo))) = N3.frac (489257115326) 1099511627776 := root129_rdn_cert (489257115326 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((489257115336 : Int)-1) * 13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 < (6079753954984133307952984228478102122848335745865842367134825690855993020875582968515306129264230812718452368649701265963358826164723460281073303465842581758444776965024441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1713865319136776819072560620243426883170051511973974689477282021639325857572474255519311883110212639476043549203645191098969658701630606644623759054461155019292143534473215 rfl
  have hInt119 : (6079753954984133307952984228478102122848335745865842367134825690855993020875582968515306129264230812718452368649701265963358826164723460281073303465842581758444776965024441 : Int) * 1099511627776 ≤ (489257115336 : Int) * 13663082166813929421298578442904641706172911474283667817909678241310557440390277635710808044027370523722197947717415441247007209532160459374336959578112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11949216847677152602226017822661214823002859962309693128432396219671231582817803380191496160917157884246154398513770250148037550830529852729713200523650844980707856465526784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) + ((q11EdgeS004G035082P06LogUp - q11EdgeS004G035082P06LogDown) / q11EdgeS004G035082P06LogDown)) + ((q11EdgeS004G035082P06LogK : Rat) * L2.hi))) = N3.frac (489257115336) 1099511627776 := root129_rup_cert (489257115336 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082P06LogPositive.lo = N3.frac (244628557663) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G035082P06LogPositive.hi = N3.frac (61157139417) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (489257115326 : Int) * 549755813888 = (244628557663 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) + ((q11EdgeS004G035082P06LogK : Rat) * L2.lo))) = q11EdgeS004G035082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (489257115336 : Int) * 137438953472 = (61157139417 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082P06LogY * q11EdgeS004G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P06LogY) * q11EdgeS004G035082P06LogP6) / ((1 : Rat) - (q11EdgeS004G035082P06LogY ^ 2))))) + ((q11EdgeS004G035082P06LogUp - q11EdgeS004G035082P06LogDown) / q11EdgeS004G035082P06LogDown)) + ((q11EdgeS004G035082P06LogK : Rat) * L2.hi))) = q11EdgeS004G035082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082P06LogValue : QI := ⟨((244628557663 : Rat) / 549755813888), ((61157139417 : Rat) / 137438953472)⟩
theorem q11EdgeS004G035082P06LogValue_exact : logI q11EdgeS004G035082P06LogArgument = q11EdgeS004G035082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P06LogArgument q11EdgeS004G035082P06LogK q11EdgeS004G035082P06LogPositive q11EdgeS004G035082P06LogValue q11EdgeS004G035082P06LogK_exact q11EdgeS004G035082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P06LogArgument = N3.frac (1734150927626929980711506338185558241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (1734150927626929980711506338185558241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734150927626929980711506338185558240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P06LogPositive.lo = N3.frac (244628557663) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G035082P06LogPositive.hi = N3.frac (61157139417) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G035082P06LogValue.lo = N3.frac (244628557663) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G035082P06LogValue.hi = N3.frac (61157139417) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (244628557663 : Int) * 549755813888 = (244628557663 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G035082P06LogPositive.lo = q11EdgeS004G035082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61157139417 : Int) * 137438953472 = (61157139417 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G035082P06LogPositive.hi = q11EdgeS004G035082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P06AtanMagnitude : Rat := ((784816981668025329 : Rat) / 1057456019375000000)
def q11EdgeS004G035082P06AtanReduced : Rat := ((784816981668025329 : Rat) / 1057456019375000000)
def q11EdgeS004G035082P06AtanRatio : Rat := ((-33100131452898684 : Rat) / 6584275022504075987)
def q11EdgeS004G035082P06AtanDown : Rat := ((-5527408757 : Rat) / 1099511627776)
def q11EdgeS004G035082P06AtanUp : Rat := ((-1381852189 : Rat) / 274877906944)
def q11EdgeS004G035082P06AtanIndex : Nat := 3
theorem q11EdgeS004G035082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P06AtanArgument = q11EdgeS004G035082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P06AtanArgument = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (784816981668025329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784816981668025329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P06AtanMagnitude = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (784816981668025329 : Int) * 1057456019375000000 = (784816981668025329 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082P06AtanArgument = q11EdgeS004G035082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P06AtanMagnitude = q11EdgeS004G035082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P06AtanMagnitude = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (784816981668025329 : Int) * 1 ≤ (1 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272639037706974671 rfl
  have hBridge6 : q11EdgeS004G035082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P06AtanReduced = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (784816981668025329 : Int) * 1057456019375000000 = (784816981668025329 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082P06AtanMagnitude = q11EdgeS004G035082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P06AtanIndex_exact : atIdx q11EdgeS004G035082P06AtanReduced = q11EdgeS004G035082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P06AtanReduced = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt12 : (1 : Int) * 1057456019375000000 ≤ (784816981668025329 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5221079833969202632 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt24 : (3 : Int) * 1057456019375000000 ≤ (784816981668025329 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3106167795219202632 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt36 : (5 : Int) * 1057456019375000000 ≤ (784816981668025329 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 991255756469202632 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G035082P06AtanIndex]
theorem q11EdgeS004G035082P06AtanRatio_exact : (q11EdgeS004G035082P06AtanReduced - (q11EdgeS004G035082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P06AtanReduced * ((q11EdgeS004G035082P06AtanIndex : Rat) / 4)) = q11EdgeS004G035082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P06AtanReduced = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G035082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((784816981668025329 : Int) * 4 - (3 : Int) * 1057456019375000000) * (1057456019375000000 : Int) = (-8275032863224671 : Int) * 1057456019375000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082P06AtanReduced - ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8275032863224671) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (784816981668025329 : Int) * (3 : Int) * (4229824077500000000 : Int) = (2354450945004075987 : Int) * 1057456019375000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082P06AtanReduced * ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2354450945004075987) (4229824077500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4229824077500000000 + (2354450945004075987 : Int) * 1) * (4229824077500000000 : Int) = (6584275022504075987 : Int) * 1 * 4229824077500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P06AtanReduced * ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6584275022504075987) (4229824077500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6584275022504075987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6584275022504075987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8275032863224671 : Int) * 4229824077500000000 * (6584275022504075987 : Int) = (-33100131452898684 : Int) * 1057456019375000000 * (6584275022504075987 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P06AtanReduced - ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P06AtanReduced * ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-33100131452898684) (6584275022504075987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P06AtanRatio = N3.frac (-33100131452898684) (6584275022504075987) := rfl
  have hInt35 : (6584275022504075987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6584275022504075987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-33100131452898684 : Int) * 6584275022504075987 = (-33100131452898684 : Int) * 6584275022504075987 := rfl
  have hBridge38 : ((q11EdgeS004G035082P06AtanReduced - ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P06AtanReduced * ((q11EdgeS004G035082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P06AtanDown_exact : rdn q11EdgeS004G035082P06AtanRatio = q11EdgeS004G035082P06AtanDown := by
  have hBridge1 : q11EdgeS004G035082P06AtanRatio = N3.frac (-33100131452898684) (6584275022504075987) := rfl
  have hInt2 : 0 < (6584275022504075987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-5527408757 : Int) * 6584275022504075987 ≤ (-33100131452898684 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4509193760288971375 rfl
  have hInt4 : (-33100131452898684 : Int) * 1099511627776 < ((-5527408757 : Int)+1) * 6584275022504075987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075081262215104611 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P06AtanRatio) = N3.frac (-5527408757) 1099511627776 := root129_rdn_cert (-5527408757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5527408757 : Int) * 1099511627776 = (-5527408757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P06AtanRatio) = q11EdgeS004G035082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P06AtanUp_exact : rup q11EdgeS004G035082P06AtanRatio = q11EdgeS004G035082P06AtanUp := by
  have hBridge1 : q11EdgeS004G035082P06AtanRatio = N3.frac (-33100131452898684) (6584275022504075987) := rfl
  have hInt2 : 0 < (6584275022504075987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-5527408756 : Int)-1) * 6584275022504075987 < (-33100131452898684 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4509193760288971374 rfl
  have hInt4 : (-33100131452898684 : Int) * 1099511627776 ≤ (-5527408756 : Int) * 6584275022504075987 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2075081262215104612 rfl
  have hBridge5 : (rup q11EdgeS004G035082P06AtanRatio) = N3.frac (-5527408756) 1099511627776 := root129_rup_cert (-5527408756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P06AtanUp = N3.frac (-1381852189) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5527408756 : Int) * 274877906944 = (-1381852189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P06AtanRatio) = q11EdgeS004G035082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P06AtanH0 : Rat := ((8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G035082P06AtanH1 : Rat := ((2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G035082P06AtanH2 : Rat := ((1224402913506745860090065081445440342432833935203610128975439431337310339213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G035082P06AtanH3 : Rat := ((144685818128694414627669015536578598341302177773839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G035082P06AtanH4 : Rat := ((13297909045532818279202495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P06AtanP1 : Rat := ((30552247566960285049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082P06AtanP2 : Rat := ((933439831392830657458875028843332932401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082P06AtanP3 : Rat := ((28518684817575429158425710471223496401833791164280007972649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082P06AtanP4 : Rat := ((871309918830676126174378318186853643127654872367612465562872399328069635624801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082P06AtanP5 : Rat := ((26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082P06AtanP6 : Rat := ((813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082P06AtanH6_exact : hsum (-q11EdgeS004G035082P06AtanDown ^ 2) 6 0 = q11EdgeS004G035082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge8 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (-30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P06AtanH5_exact : hsum (-q11EdgeS004G035082P06AtanDown ^ 2) 5 1 = q11EdgeS004G035082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge8 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (-30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-30552247566960285049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH6)) = q11EdgeS004G035082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P06AtanDown ^ 2) 5 0 q11EdgeS004G035082P06AtanH6 q11EdgeS004G035082P06AtanH5 q11EdgeS004G035082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fd4f19659bbaa40 : q11EdgeS004G035082P06AtanH4 = N3.frac (13297909045532818279202495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanH4_exact : hsum (-q11EdgeS004G035082P06AtanDown ^ 2) 4 2 = q11EdgeS004G035082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge8 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (-30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P06AtanH4 = N3.frac (13297909045532818279202495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fd4f19659bbaa40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-30552247566960285049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-30552247566960285049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH5) = N3.frac (-30552247566960285049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-30552247566960285049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297909045532818279202495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH5)) = N3.frac (13297909045532818279202495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297909045532818279202495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297909045532818279202495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH5)) = q11EdgeS004G035082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P06AtanDown ^ 2) 4 1 q11EdgeS004G035082P06AtanH5 q11EdgeS004G035082P06AtanH4 q11EdgeS004G035082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed6ba8fab7ed7116 : q11EdgeS004G035082P06AtanH3 = N3.frac (144685818128694414627669015536578598341302177773839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanH3_exact : hsum (-q11EdgeS004G035082P06AtanDown ^ 2) 3 3 = q11EdgeS004G035082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge8 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (-30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P06AtanH3 = N3.frac (144685818128694414627669015536578598341302177773839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed6ba8fab7ed7116
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P06AtanH4 = N3.frac (13297909045532818279202495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fd4f19659bbaa40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-30552247566960285049 : Int) * (13297909045532818279202495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-406281009282039213683271761917229233591997255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH4) = N3.frac (-406281009282039213683271761917229233591997255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-406281009282039213683271761917229233591997255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685818128694414627669015536578598341302177773839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH4)) = N3.frac (144685818128694414627669015536578598341302177773839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685818128694414627669015536578598341302177773839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685818128694414627669015536578598341302177773839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH4)) = q11EdgeS004G035082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P06AtanDown ^ 2) 3 2 q11EdgeS004G035082P06AtanH4 q11EdgeS004G035082P06AtanH3 q11EdgeS004G035082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fe4e93218d246b6 : q11EdgeS004G035082P06AtanH2 = N3.frac (1224402913506745860090065081445440342432833935203610128975439431337310339213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanH2_exact : hsum (-q11EdgeS004G035082P06AtanDown ^ 2) 2 4 = q11EdgeS004G035082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge8 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (-30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P06AtanH2 = N3.frac (1224402913506745860090065081445440342432833935203610128975439431337310339213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fe4e93218d246b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P06AtanH3 = N3.frac (144685818128694414627669015536578598341302177773839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed6ba8fab7ed7116
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30552247566960285049 : Int) * (144685818128694414627669015536578598341302177773839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-4420476934896062232017313880437807122481066238761800566733231695033111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH3) = N3.frac (-4420476934896062232017313880437807122481066238761800566733231695033111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-4420476934896062232017313880437807122481066238761800566733231695033111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224402913506745860090065081445440342432833935203610128975439431337310339213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH3)) = N3.frac (1224402913506745860090065081445440342432833935203610128975439431337310339213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224402913506745860090065081445440342432833935203610128975439431337310339213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224402913506745860090065081445440342432833935203610128975439431337310339213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH3)) = q11EdgeS004G035082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P06AtanDown ^ 2) 2 3 q11EdgeS004G035082P06AtanH3 q11EdgeS004G035082P06AtanH2 q11EdgeS004G035082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51a0ec6d6a609f51 : q11EdgeS004G035082P06AtanH1 = N3.frac (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanH1_exact : hsum (-q11EdgeS004G035082P06AtanDown ^ 2) 1 5 = q11EdgeS004G035082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge8 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (-30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P06AtanH1 = N3.frac (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51a0ec6d6a609f51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P06AtanH2 = N3.frac (1224402913506745860090065081445440342432833935203610128975439431337310339213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fe4e93218d246b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-30552247566960285049 : Int) * (1224402913506745860090065081445440342432833935203610128975439431337310339213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-37408260935165560540309835635460181755040780785366389992078677017535840110325294800177362326437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH2) = N3.frac (-37408260935165560540309835635460181755040780785366389992078677017535840110325294800177362326437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-37408260935165560540309835635460181755040780785366389992078677017535840110325294800177362326437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH2)) = N3.frac (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH2)) = q11EdgeS004G035082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P06AtanDown ^ 2) 1 4 q11EdgeS004G035082P06AtanH2 q11EdgeS004G035082P06AtanH1 q11EdgeS004G035082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7df4c38b159cb8ca : q11EdgeS004G035082P06AtanH0 = N3.frac (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanH0_exact : hsum (-q11EdgeS004G035082P06AtanDown ^ 2) 0 6 = q11EdgeS004G035082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge8 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (-30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P06AtanH0 = N3.frac (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7df4c38b159cb8ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P06AtanH1 = N3.frac (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51a0ec6d6a609f51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-30552247566960285049 : Int) * (2467027618227715979605709760790197232184368682541148582898840978357646247436529509981721033049418843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-75373238546621562508902007211438497621985007772242264344063555816693750311677122727070463001357855375087477931071778307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH1) = N3.frac (-75373238546621562508902007211438497621985007772242264344063555816693750311677122727070463001357855375087477931071778307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-75373238546621562508902007211438497621985007772242264344063555816693750311677122727070463001357855375087477931071778307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH1)) = N3.frac (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P06AtanDown ^ 2)) * q11EdgeS004G035082P06AtanH1)) = q11EdgeS004G035082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P06AtanDown ^ 2) 0 5 q11EdgeS004G035082P06AtanH1 q11EdgeS004G035082P06AtanH0 q11EdgeS004G035082P06AtanH1_exact hBridge33
theorem q11EdgeS004G035082P06AtanP0_exact : (q11EdgeS004G035082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a25eca52a619b70 : q11EdgeS004G035082P06AtanP1 = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanP1_exact : (q11EdgeS004G035082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P06AtanP1 = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a25eca52a619b70
  have hBridge2 : q11EdgeS004G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge10 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (30552247566960285049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06AtanP0 * (q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30552247566960285049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (30552247566960285049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P06AtanP0 * (q11EdgeS004G035082P06AtanDown ^ 2)) = q11EdgeS004G035082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06AtanDown ^ 2) 0 q11EdgeS004G035082P06AtanP0 q11EdgeS004G035082P06AtanP1 q11EdgeS004G035082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb29ce870dea8fac : q11EdgeS004G035082P06AtanP2 = N3.frac (933439831392830657458875028843332932401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanP2_exact : (q11EdgeS004G035082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P06AtanP2 = N3.frac (933439831392830657458875028843332932401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb29ce870dea8fac
  have hBridge2 : q11EdgeS004G035082P06AtanP1 = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a25eca52a619b70
  have hBridge3 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge10 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30552247566960285049 : Int) * (30552247566960285049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (933439831392830657458875028843332932401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06AtanP1 * (q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (933439831392830657458875028843332932401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (933439831392830657458875028843332932401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (933439831392830657458875028843332932401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P06AtanP1 * (q11EdgeS004G035082P06AtanDown ^ 2)) = q11EdgeS004G035082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06AtanDown ^ 2) 1 q11EdgeS004G035082P06AtanP1 q11EdgeS004G035082P06AtanP2 q11EdgeS004G035082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_92fb85c6fead0f93 : q11EdgeS004G035082P06AtanP3 = N3.frac (28518684817575429158425710471223496401833791164280007972649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanP3_exact : (q11EdgeS004G035082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P06AtanP3 = N3.frac (28518684817575429158425710471223496401833791164280007972649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92fb85c6fead0f93
  have hBridge2 : q11EdgeS004G035082P06AtanP2 = N3.frac (933439831392830657458875028843332932401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb29ce870dea8fac
  have hBridge3 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge10 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (933439831392830657458875028843332932401 : Int) * (30552247566960285049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28518684817575429158425710471223496401833791164280007972649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06AtanP2 * (q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (28518684817575429158425710471223496401833791164280007972649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28518684817575429158425710471223496401833791164280007972649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28518684817575429158425710471223496401833791164280007972649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P06AtanP2 * (q11EdgeS004G035082P06AtanDown ^ 2)) = q11EdgeS004G035082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06AtanDown ^ 2) 2 q11EdgeS004G035082P06AtanP2 q11EdgeS004G035082P06AtanP3 q11EdgeS004G035082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3900868108dfc3c9 : q11EdgeS004G035082P06AtanP4 = N3.frac (871309918830676126174378318186853643127654872367612465562872399328069635624801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanP4_exact : (q11EdgeS004G035082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P06AtanP4 = N3.frac (871309918830676126174378318186853643127654872367612465562872399328069635624801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3900868108dfc3c9
  have hBridge2 : q11EdgeS004G035082P06AtanP3 = N3.frac (28518684817575429158425710471223496401833791164280007972649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92fb85c6fead0f93
  have hBridge3 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge10 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28518684817575429158425710471223496401833791164280007972649 : Int) * (30552247566960285049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (871309918830676126174378318186853643127654872367612465562872399328069635624801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06AtanP3 * (q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (871309918830676126174378318186853643127654872367612465562872399328069635624801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871309918830676126174378318186853643127654872367612465562872399328069635624801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (871309918830676126174378318186853643127654872367612465562872399328069635624801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P06AtanP3 * (q11EdgeS004G035082P06AtanDown ^ 2)) = q11EdgeS004G035082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06AtanDown ^ 2) 3 q11EdgeS004G035082P06AtanP3 q11EdgeS004G035082P06AtanP4 q11EdgeS004G035082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11ab8ffec8871555 : q11EdgeS004G035082P06AtanP5 = N3.frac (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanP5_exact : (q11EdgeS004G035082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P06AtanP5 = N3.frac (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11ab8ffec8871555
  have hBridge2 : q11EdgeS004G035082P06AtanP4 = N3.frac (871309918830676126174378318186853643127654872367612465562872399328069635624801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3900868108dfc3c9
  have hBridge3 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge10 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871309918830676126174378318186853643127654872367612465562872399328069635624801 : Int) * (30552247566960285049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06AtanP4 * (q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P06AtanP4 * (q11EdgeS004G035082P06AtanDown ^ 2)) = q11EdgeS004G035082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06AtanDown ^ 2) 4 q11EdgeS004G035082P06AtanP4 q11EdgeS004G035082P06AtanP5 q11EdgeS004G035082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f5596b5eea622b5 : q11EdgeS004G035082P06AtanP6 = N3.frac (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanP6_exact : (q11EdgeS004G035082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P06AtanP6 = N3.frac (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f5596b5eea622b5
  have hBridge2 : q11EdgeS004G035082P06AtanP5 = N3.frac (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11ab8ffec8871555
  have hBridge3 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5527408757 : Int) * (-5527408757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (30552247566960285049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P06AtanDown ^ 2) = (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanDown) := pow_two q11EdgeS004G035082P06AtanDown
  have hBridge10 : (q11EdgeS004G035082P06AtanDown ^ 2) = N3.frac (30552247566960285049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26620476347662888130143960709913965817269726543428097180591148564845649295065836158605740173900249 : Int) * (30552247566960285049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P06AtanP5 * (q11EdgeS004G035082P06AtanDown ^ 2)) = N3.frac (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P06AtanP5 * (q11EdgeS004G035082P06AtanDown ^ 2)) = q11EdgeS004G035082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P06AtanDown ^ 2) 5 q11EdgeS004G035082P06AtanP5 q11EdgeS004G035082P06AtanP6 q11EdgeS004G035082P06AtanP5_exact hBridge19
def q11EdgeS004G035082P06AtanSeries : QI := ⟨((-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041 : Rat) / (3465 * 2 ^ 520)), ((-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G035082P06AtanShifted : QI := ⟨((724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Rat) / (330448150634765625 * 2 ^ 520)), ((724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G035082P06AtanPositive : QI := ⟨((724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Rat) / (330448150634765625 * 2 ^ 520)), ((724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G035082P06AtanValue : QI := ⟨((351004794705 : Rat) / 549755813888), ((175502397353 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_29846438dac9aa59 : q11EdgeS004G035082P06AtanSeries.lo = N3.frac (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bc07a90ea5fb3c0 : q11EdgeS004G035082P06AtanSeries.hi = N3.frac (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanSeries_exact : atser q11EdgeS004G035082P06AtanRatio = q11EdgeS004G035082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P06AtanRatio q11EdgeS004G035082P06AtanDown q11EdgeS004G035082P06AtanUp q11EdgeS004G035082P06AtanH0 q11EdgeS004G035082P06AtanP6 q11EdgeS004G035082P06AtanSeries
    q11EdgeS004G035082P06AtanDown_exact q11EdgeS004G035082P06AtanUp_exact q11EdgeS004G035082P06AtanH0_exact q11EdgeS004G035082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P06AtanDown = N3.frac (-5527408757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P06AtanUp = N3.frac (-1381852189) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G035082P06AtanH0 = N3.frac (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7df4c38b159cb8ca
  have hBridge7 : q11EdgeS004G035082P06AtanP6 = N3.frac (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f5596b5eea622b5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5527408757 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527408756 rfl
  have hBridge11 : q11EdgeS004G035082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-5527408757 : Int) * (8947420454332591641595251028983224706054808587145487229693890606857527316538043062268994078652676228070029403407638992769533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-49456050171838885630258595987215137046346099906546763746441681369744340740799090146028734159925949344520009733642869409328976387000481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanH0) = N3.frac (-49456050171838885630258595987215137046346099906546763746441681369744340740799090146028734159925949344520009733642869409328976387000481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082P06AtanDown) = N3.frac (5527408757) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5527408757) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5527408757 : Int) * (813315383724207289096639912392605405897460011002557859781699832110490614789423892597266127115464984211619003132077201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4495526574199998642635998071034599942603159908872854663556545760352955615753375334927156265277496303858169619059853948407449157 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082P06AtanDown) * q11EdgeS004G035082P06AtanP6) = N3.frac (4495526574199998642635998071034599942603159908872854663556545760352955615753375334927156265277496303858169619059853948407449157) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4495526574199998642635998071034599942603159908872854663556545760352955615753375334927156265277496303858169619059853948407449157 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (345809736476922972510461390079584610969473839144065743350503520027150431981028871917473558867499715681397663004604149877496089 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082P06AtanDown) * q11EdgeS004G035082P06AtanP6) / (13 : Rat)) = N3.frac (345809736476922972510461390079584610969473839144065743350503520027150431981028871917473558867499715681397663004604149877496089) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-49456050171838885630258595987215137046346099906546763746441681369744340740799090146028734159925949344520009733642869409328976387000481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (345809736476922972510461390079584610969473839144065743350503520027150431981028871917473558867499715681397663004604149877496089 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanH0) - (((-q11EdgeS004G035082P06AtanDown) * q11EdgeS004G035082P06AtanP6) / (13 : Rat))) = N3.frac (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-49456050171838885630258595987215137046346099906546763746441681369744340740799090146028734159925949344520009733642869409328976387000481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (345809736476922972510461390079584610969473839144065743350503520027150431981028871917473558867499715681397663004604149877496089 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-59788695988892546847952272356590749502913910210189260829863575350100155592915772492185594788307397583804958408846174086083831733960898143017894824373621722271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanH0) + (((-q11EdgeS004G035082P06AtanDown) * q11EdgeS004G035082P06AtanP6) / (13 : Rat))) = N3.frac (-59788695988892546847952272356590749502913910210189260829863575350100155592915772492185594788307397583804958408846174086083831733960898143017894824373621722271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1381852189 : Int) * 1099511627776 - (-5527408757 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G035082P06AtanUp - q11EdgeS004G035082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-59788695988892546847952272356590749502913910210189260829863575350100155592915772492185594788307397583804958408846174086083831733960898143017894824373621722271 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanH0) + (((-q11EdgeS004G035082P06AtanDown) * q11EdgeS004G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P06AtanUp - q11EdgeS004G035082P06AtanDown)) = N3.frac (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082P06AtanSeries.lo = N3.frac (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29846438dac9aa59
  have hBridge53 : q11EdgeS004G035082P06AtanSeries.hi = N3.frac (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc07a90ea5fb3c0
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanH0) - (((-q11EdgeS004G035082P06AtanDown) * q11EdgeS004G035082P06AtanP6) / (13 : Rat))) = q11EdgeS004G035082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082P06AtanDown * q11EdgeS004G035082P06AtanH0) + (((-q11EdgeS004G035082P06AtanDown) * q11EdgeS004G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P06AtanUp - q11EdgeS004G035082P06AtanDown)) = q11EdgeS004G035082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a0fbb97f9fea3e8c : q11EdgeS004G035082P06AtanShifted.lo = N3.frac (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4d7a506c1c50c5f : q11EdgeS004G035082P06AtanShifted.hi = N3.frac (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanShifted_exact : atanS q11EdgeS004G035082P06AtanReduced = q11EdgeS004G035082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P06AtanReduced q11EdgeS004G035082P06AtanRatio q11EdgeS004G035082P06AtanIndex q11EdgeS004G035082P06AtanSeries q11EdgeS004G035082P06AtanShifted
    q11EdgeS004G035082P06AtanIndex_exact q11EdgeS004G035082P06AtanRatio_exact q11EdgeS004G035082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P06AtanSeries.lo = N3.frac (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29846438dac9aa59
  have hBridge9 : q11EdgeS004G035082P06AtanSeries.hi = N3.frac (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc07a90ea5fb3c0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-59788695988892546847952272358987210976698986409686758263115096704118609298184148093604584182095550077433488491234265849035604763632983947639801583024669619041 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G035082P06AtanSeries.lo) = N3.frac (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-59788695978075688121107359274853515101680588960770368265529450312373176727813859417175106914590536936689958728777373769748157785628170907289160915787326262431 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G035082P06AtanSeries.hi) = N3.frac (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P06AtanShifted.lo = N3.frac (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0fbb97f9fea3e8c
  have hBridge21 : q11EdgeS004G035082P06AtanShifted.hi = N3.frac (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d7a506c1c50c5f
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G035082P06AtanSeries.lo) = q11EdgeS004G035082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G035082P06AtanSeries.hi) = q11EdgeS004G035082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_25154053d8c50981 : q11EdgeS004G035082P06AtanPositive.lo = N3.frac (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d86e4d1cc986716 : q11EdgeS004G035082P06AtanPositive.hi = N3.frac (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P06AtanPositive_exact : atanP q11EdgeS004G035082P06AtanMagnitude = q11EdgeS004G035082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P06AtanMagnitude q11EdgeS004G035082P06AtanReduced q11EdgeS004G035082P06AtanShifted q11EdgeS004G035082P06AtanPositive
    q11EdgeS004G035082P06AtanReduced_exact q11EdgeS004G035082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P06AtanMagnitude = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hInt5 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (784816981668025329 : Int) * 1 ≤ (1 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272639037706974671 rfl
  have hBridge8 : q11EdgeS004G035082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P06AtanShifted.lo = N3.frac (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0fbb97f9fea3e8c
  have hBridge10 : q11EdgeS004G035082P06AtanShifted.hi = N3.frac (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d7a506c1c50c5f
  have hBridge11 : q11EdgeS004G035082P06AtanPositive.lo = N3.frac (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25154053d8c50981
  have hBridge12 : q11EdgeS004G035082P06AtanPositive.hi = N3.frac (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d86e4d1cc986716
  have hInt13 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G035082P06AtanShifted.lo = q11EdgeS004G035082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G035082P06AtanShifted.hi = q11EdgeS004G035082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G035082P06AtanValue_exact : atanI q11EdgeS004G035082P06AtanArgument = q11EdgeS004G035082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P06AtanArgument q11EdgeS004G035082P06AtanMagnitude q11EdgeS004G035082P06AtanPositive q11EdgeS004G035082P06AtanValue
    q11EdgeS004G035082P06AtanMagnitude_exact q11EdgeS004G035082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P06AtanArgument = N3.frac (784816981668025329) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (784816981668025329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784816981668025329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P06AtanPositive.lo = N3.frac (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25154053d8c50981
  have hBridge10 : q11EdgeS004G035082P06AtanPositive.hi = N3.frac (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d86e4d1cc986716
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (702009589410 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 644568673779406229288652542377180933985934223082518987908614387017869016387022925637412749553461389673402706549891773926103096073380662964159639375961916503983030003950419968 rfl
  have hInt13 : (724176268915607439341633632227133735134201270251348609454043119204017840379950726009256576075868214776247274959510558986268498123983548992568700698721253204694621087131948143 : Int) * 1099511627776 < ((702009589410 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 489661171856606928670917687573582172257132245871402961647346072027441344067196807629640337437464400779379529500307790678590683319768625728818695433756867496016969996049580031 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P06AtanPositive.lo) = N3.frac (702009589410) 1099511627776 := root129_rdn_cert (702009589410 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((702009589412 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 644568675026505133387313778325828214412917181218113754633031088958947682578376125257629766121802423828418822994741685989858792668256044450670779190105028912118853424593764351 rfl
  have hInt17 : (724176268916639015377966542290906888172819791043673143273862087314030248559438545358494822119334921266863678953107862576641118977168301802751267771727582974021335078679948177 : Int) * 1099511627776 ≤ (702009589412 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 489661170609508024572256451624934891830149287735808194922929370086362677875843608009423320869123366624363413055457878614834986724893244242307555619613755087881146575406235648 rfl
  have hBridge18 : (rup q11EdgeS004G035082P06AtanPositive.hi) = N3.frac (702009589412) 1099511627776 := root129_rup_cert (702009589412 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P06AtanValue.lo = N3.frac (351004794705) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G035082P06AtanValue.hi = N3.frac (175502397353) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (702009589410 : Int) * 549755813888 = (351004794705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P06AtanPositive.lo) = q11EdgeS004G035082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (702009589412 : Int) * 274877906944 = (175502397353 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P06AtanPositive.hi) = q11EdgeS004G035082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P06 : EV := ⟨⟨((67746484569 : Rat) / 1099511627776), ((2117077643 : Rat) / 34359738368)⟩, ⟨((244628557663 : Rat) / 1099511627776), ((61157139417 : Rat) / 274877906944)⟩, ⟨((351004794705 : Rat) / 549755813888), ((175502397353 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G035082P06AtU_exact : edge q11EdgeS004G035082P06U q11EdgeS004G035082Y = q11EdgeS004G035082P06 := by
  refine q11Edge082_exact q11EdgeS004G035082P06U q11EdgeS004G035082Y q11EdgeS004G035082P06LogArgument q11EdgeS004G035082P06AtanArgument q11EdgeS004G035082P06LogValue q11EdgeS004G035082P06AtanValue q11EdgeS004G035082P06
    q11EdgeS004G035082P06LogArgument_exact q11EdgeS004G035082P06AtanArgument_exact q11EdgeS004G035082P06LogValue_exact q11EdgeS004G035082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P06U = N3.frac (784816981668025329) (1054187765894605000) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (1054187765894605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054187765894604999 rfl
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (784816981668025329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784816981668025329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P06LogValue.lo = N3.frac (244628557663) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G035082P06LogValue.hi = N3.frac (61157139417) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (244628557663 : Int) * (1099511627776 : Int) = (244628557663 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.lo) = N3.frac (244628557663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (61157139417 : Int) * (274877906944 : Int) = (61157139417 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.hi) = N3.frac (61157139417) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P06AtanValue.lo = N3.frac (351004794705) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G035082P06AtanValue.hi = N3.frac (175502397353) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((244628557663 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-854883070113 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.lo) - (1 : Rat)) = N3.frac (-854883070113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (784816981668025329 : Int) * (-854883070113 : Int) * (1159091706460321960406548480000 : Int) = (-670926750765179533021766892177 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.lo) - (1 : Rat))) = N3.frac (-670926750765179533021766892177) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (351004794705 : Int) * (14488646330754024505081856 : Int) = (9279303324757209435234375 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.lo) = N3.frac (9279303324757209435234375) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-670926750765179533021766892177 : Int) * 14488646330754024505081856 + (9279303324757209435234375 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (71417515215397221796983107823 : Int) * 1159091706460321960406548480000 * 14488646330754024505081856 := rfl
  have hBridge57 : ((q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.lo)) = N3.frac (71417515215397221796983107823) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((61157139417 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-213720767527 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.hi) - (1 : Rat)) = N3.frac (-213720767527) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (784816981668025329 : Int) * (-213720767527 : Int) * (289772926615080490101637120000 : Int) = (-167731687690313862028356691383 : Int) * 1054187765894605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.hi) - (1 : Rat))) = N3.frac (-167731687690313862028356691383) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (7244323165377012252540928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (175502397353 : Int) * (7244323165377012252540928 : Int) = (4639651662391822917859375 : Int) * 210837553178921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.hi) = N3.frac (4639651662391822917859375) (7244323165377012252540928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (7244323165377012252540928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-167731687690313862028356691383 : Int) * 7244323165377012252540928 + (4639651662391822917859375 : Int) * 289772926615080490101637120000) * (289772926615080490101637120000 : Int) = (17854378805359054686018308617 : Int) * 289772926615080490101637120000 * 7244323165377012252540928 := rfl
  have hBridge77 : ((q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.hi)) = N3.frac (17854378805359054686018308617) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (67746484569 : Int) * 1159091706460321960406548480000 ≤ (71417515215397221796983107823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428567294974939121571644571648 rfl
  have hInt80 : (71417515215397221796983107823 : Int) * 1099511627776 < ((67746484569 : Int)+1) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730524411485382838834903908351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.lo))) = N3.frac (67746484569) 1099511627776 := root129_rdn_cert (67746484569 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (289772926615080490101637120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((67746484576 : Int)-1) * 289772926615080490101637120000 < (17854378805359054686018308617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28491104910591763288573345791 rfl
  have hInt84 : (17854378805359054686018308617 : Int) * 1099511627776 ≤ (67746484576 : Int) * 289772926615080490101637120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261281821704488726813063774208 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.hi))) = N3.frac (67746484576) 1099511627776 := root129_rup_cert (67746484576 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P06.g.lo = N3.frac (67746484569) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (67746484569 : Int) * 1099511627776 = (67746484569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.lo))) = q11EdgeS004G035082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P06.g.hi = N3.frac (2117077643) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (67746484576 : Int) * 34359738368 = (2117077643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P06AtanValue.hi))) = q11EdgeS004G035082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P06.l.lo = N3.frac (244628557663) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (244628557663 : Int) * 1099511627776 = (244628557663 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.lo) = q11EdgeS004G035082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P06.l.hi = N3.frac (61157139417) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (61157139417 : Int) * 274877906944 = (61157139417 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P06LogValue.hi) = q11EdgeS004G035082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P06.a.lo = N3.frac (351004794705) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (351004794705 : Int) * 549755813888 = (351004794705 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G035082P06AtanValue.lo = q11EdgeS004G035082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P06.a.hi = N3.frac (175502397353) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (175502397353 : Int) * 274877906944 = (175502397353 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G035082P06AtanValue.hi = q11EdgeS004G035082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P06_exact : edge (q11EdgeS004G035082X - pinnedEdge 6) q11EdgeS004G035082Y = q11EdgeS004G035082P06 := by
  rw [q11EdgeS004G035082P06U_exact]
  exact q11EdgeS004G035082P06AtU_exact

end Li2Lean.P0.Q11Data
end
