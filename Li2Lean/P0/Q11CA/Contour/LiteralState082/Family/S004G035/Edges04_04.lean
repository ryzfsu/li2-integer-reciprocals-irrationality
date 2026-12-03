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
def q11EdgeS004G035082P04U : Rat := ((1048363923141676579 : Rat) / 1054187765894605000)
def q11EdgeS004G035082P04LogArgument : Rat := ((2217280148257427532726016087037143241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082P04AtanArgument : Rat := ((1048363923141676579 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082P04U_exact : q11EdgeS004G035082X - pinnedEdge 4 = q11EdgeS004G035082P04U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (24 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (1048363923141676579 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 4) = N3.frac (1048363923141676579) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P04U = N3.frac (1048363923141676579) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048363923141676579 : Int) * 1054187765894605000 = (1048363923141676579 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 4) = q11EdgeS004G035082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P04LogArgument_exact : q11EdgeS004G035082P04U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P04LogArgument := by
  have hBridge1 : q11EdgeS004G035082P04U = N3.frac (1048363923141676579) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048363923141676579 : Int) * (1048363923141676579 : Int) * (1111311845761858516815968106025000000 : Int) = (1099066915345007157335391087037143241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082P04U * q11EdgeS004G035082P04U) = N3.frac (1099066915345007157335391087037143241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04U ^ 2) = (q11EdgeS004G035082P04U * q11EdgeS004G035082P04U) := pow_two q11EdgeS004G035082P04U
  have hBridge8 : (q11EdgeS004G035082P04U ^ 2) = N3.frac (1099066915345007157335391087037143241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1099066915345007157335391087037143241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (2217280148257427532726016087037143241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P04U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (2217280148257427532726016087037143241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P04LogArgument = N3.frac (2217280148257427532726016087037143241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2217280148257427532726016087037143241 : Int) * 1111311845761858516815968106025000000 = (2217280148257427532726016087037143241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082P04U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P04AtanArgument_exact : q11EdgeS004G035082P04U / q11EdgeS004G035082Y = q11EdgeS004G035082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P04U = N3.frac (1048363923141676579) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1048363923141676579 : Int) * 210837553178921 * (1057456019375000000 : Int) = (1048363923141676579 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P04U / q11EdgeS004G035082Y) = N3.frac (1048363923141676579) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P04AtanArgument = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048363923141676579 : Int) * 1057456019375000000 = (1048363923141676579 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082P04U / q11EdgeS004G035082Y) = q11EdgeS004G035082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P04LogK : Int := 1
def q11EdgeS004G035082P04LogDown : Rat := ((274217056439 : Rat) / 274877906944)
def q11EdgeS004G035082P04LogUp : Rat := ((1096868225757 : Rat) / 1099511627776)
def q11EdgeS004G035082P04LogY : Rat := ((-660850505 : Rat) / 549094963383)
theorem q11EdgeS004G035082P04LogK_exact : logRed q11EdgeS004G035082P04LogArgument = q11EdgeS004G035082P04LogK := by
  have hBridge1 : q11EdgeS004G035082P04LogArgument = N3.frac (2217280148257427532726016087037143241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (103796182545133544941528121155690361 : Int) * 2217280148257427532726016087037143241 + (-207093279802531880143667330989213944 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P04LogArgument.num = (2217280148257427532726016087037143241 : Int) ∧ q11EdgeS004G035082P04LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (103796182545133544941528121155690361) (-207093279802531880143667330989213944) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 2217280148257427532726016087037143241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2217280148257427532726016087037143241 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2217280148257427532726016087037143241 = 120 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2217280148257427532726016087037143241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (2217280148257427532726016087037143241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P04LogArgument / pow2z (1 : Int)) = N3.frac (2217280148257427532726016087037143241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2217280148257427532726016087037143241 : Int) * 3 ≤ (4 : Int) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2238654321322585536349696587088570277 rfl
  have hBridge42 : (q11EdgeS004G035082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2222623691523717033631936212050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222623691523717033631936212049999999 rfl
  have hInt45 : (2 : Int) * 2222623691523717033631936212050000000 ≤ (2217280148257427532726016087037143241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206593061724848530914175837011429723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2217280148257427532726016087037143241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G035082P04LogDown_exact : rdn (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK) = q11EdgeS004G035082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogArgument = N3.frac (2217280148257427532726016087037143241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2222623691523717033631936212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2217280148257427532726016087037143241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (2217280148257427532726016087037143241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK) = N3.frac (2217280148257427532726016087037143241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222623691523717033631936212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1096868225756 : Int) * 2222623691523717033631936212050000000 ≤ (2217280148257427532726016087037143241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1064197515884204831520570324986262016 rfl
  have hInt18 : (2217280148257427532726016087037143241 : Int) * 1099511627776 < ((1096868225756 : Int)+1) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158426175639512202111365887063737983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK)) = N3.frac (1096868225756) 1099511627776 := root129_rdn_cert (1096868225756 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P04LogDown = N3.frac (274217056439) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1096868225756 : Int) * 274877906944 = (274217056439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK)) = q11EdgeS004G035082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P04LogUp_exact : rup (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK) = q11EdgeS004G035082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogArgument = N3.frac (2217280148257427532726016087037143241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2222623691523717033631936212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2217280148257427532726016087037143241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (2217280148257427532726016087037143241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK) = N3.frac (2217280148257427532726016087037143241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222623691523717033631936212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1096868225757 : Int)-1) * 2222623691523717033631936212050000000 < (2217280148257427532726016087037143241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1064197515884204831520570324986262015 rfl
  have hInt18 : (2217280148257427532726016087037143241 : Int) * 1099511627776 ≤ (1096868225757 : Int) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1158426175639512202111365887063737984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK)) = N3.frac (1096868225757) 1099511627776 := root129_rup_cert (1096868225757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P04LogUp = N3.frac (1096868225757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1096868225757 : Int) * 1099511627776 = (1096868225757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P04LogArgument / pow2z q11EdgeS004G035082P04LogK)) = q11EdgeS004G035082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P04LogY_exact : logCoordinate q11EdgeS004G035082P04LogDown = q11EdgeS004G035082P04LogY := by
  have hBridge1 : q11EdgeS004G035082P04LogDown = N3.frac (274217056439) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((274217056439 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-660850505 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P04LogDown - (1 : Rat)) = N3.frac (-660850505) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((274217056439 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (549094963383 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P04LogDown + (1 : Rat)) = N3.frac (549094963383) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-660850505 : Int) * 274877906944 * (549094963383 : Int) = (-660850505 : Int) * 274877906944 * (549094963383 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P04LogDown - (1 : Rat)) / (q11EdgeS004G035082P04LogDown + (1 : Rat))) = N3.frac (-660850505) (549094963383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P04LogDown = ((q11EdgeS004G035082P04LogDown - (1 : Rat)) / (q11EdgeS004G035082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P04LogDown = N3.frac (-660850505) (549094963383) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt23 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-660850505 : Int) * 549094963383 = (-660850505 : Int) * 549094963383 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P04LogDown = q11EdgeS004G035082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P04LogH0 : Rat := ((27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364 : Rat) / 27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939)
def q11EdgeS004G035082P04LogH1 : Rat := ((30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337 : Rat) / 90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251)
def q11EdgeS004G035082P04LogH2 : Rat := ((301493459581374149805879053277917702864880681554694439538188949734311584 : Rat) / 1507465738241477036481037547007251933507729880813796018325347073587412295)
def q11EdgeS004G035082P04LogH3 : Rat := ((999960891219398397967072156775987222752072846231 : Rat) / 6999718352692485654853719674112110430559037777517)
def q11EdgeS004G035082P04LogH4 : Rat := ((368506888605429871960756 : Rat) / 3316558066938359218851579)
def q11EdgeS004G035082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P04LogP1 : Rat := ((436723389958755025 : Rat) / 301505278812578110804689)
def q11EdgeS004G035082P04LogP2 : Rat := ((190727319337066809396770647962750625 : Rat) / 90905433151850463050048307456001434163104386721)
def q11EdgeS004G035082P04LogP3 : Rat := ((83295081458629826138367195303889476218661299540640625 : Rat) / 27408467968026855208746137218313671518322361469341745787733583156134769)
def q11EdgeS004G035082P04LogP4 : Rat := ((36376910341503458873874179884575390728409105147792236688697515937890625 : Rat) / 8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841)
def q11EdgeS004G035082P04LogP5 : Rat := ((15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625 : Rat) / 2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449)
def q11EdgeS004G035082P04LogP6 : Rat := ((6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625 : Rat) / 751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361)
theorem q11EdgeS004G035082P04LogH6_exact : hsum (q11EdgeS004G035082P04LogY ^ 2) 6 0 = q11EdgeS004G035082P04LogH6 := by
  have hBridge1 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt2 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge6 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge8 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P04LogH5_exact : hsum (q11EdgeS004G035082P04LogY ^ 2) 5 1 = q11EdgeS004G035082P04LogH5 := by
  have hBridge1 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt2 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge6 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge8 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436723389958755025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 301505278812578110804689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH6)) = q11EdgeS004G035082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 5 0 q11EdgeS004G035082P04LogH6 q11EdgeS004G035082P04LogH5 q11EdgeS004G035082P04LogH6_exact hBridge32
theorem q11EdgeS004G035082P04LogH4_exact : hsum (q11EdgeS004G035082P04LogY ^ 2) 4 2 = q11EdgeS004G035082P04LogH4 := by
  have hBridge1 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt2 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge6 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge8 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogH4 = N3.frac (368506888605429871960756) (3316558066938359218851579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3316558066938359218851579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436723389958755025 : Int) * (1 : Int) * (3316558066938359218851579 : Int) = (436723389958755025 : Int) * 301505278812578110804689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH5) = N3.frac (436723389958755025) (3316558066938359218851579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3316558066938359218851579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3316558066938359218851579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3316558066938359218851579 + (436723389958755025 : Int) * 9) * (3316558066938359218851579 : Int) = (368506888605429871960756 : Int) * 9 * 3316558066938359218851579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH5)) = N3.frac (368506888605429871960756) (3316558066938359218851579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3316558066938359218851579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3316558066938359218851579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (368506888605429871960756 : Int) * 3316558066938359218851579 = (368506888605429871960756 : Int) * 3316558066938359218851579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH5)) = q11EdgeS004G035082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 4 1 q11EdgeS004G035082P04LogH5 q11EdgeS004G035082P04LogH4 q11EdgeS004G035082P04LogH5_exact hBridge32
theorem q11EdgeS004G035082P04LogH3_exact : hsum (q11EdgeS004G035082P04LogY ^ 2) 3 3 = q11EdgeS004G035082P04LogH3 := by
  have hBridge1 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt2 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge6 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge8 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogH3 = N3.frac (999960891219398397967072156775987222752072846231) (6999718352692485654853719674112110430559037777517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P04LogH4 = N3.frac (368506888605429871960756) (3316558066938359218851579) := rfl
  have hInt19 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3316558066938359218851579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (999959764670355093550531382016015775794148253931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436723389958755025 : Int) * (368506888605429871960756 : Int) * (999959764670355093550531382016015775794148253931 : Int) = (160935577614916648682108567349565417798900 : Int) * 301505278812578110804689 * 3316558066938359218851579 := rfl
  have hBridge23 : ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH4) = N3.frac (160935577614916648682108567349565417798900) (999959764670355093550531382016015775794148253931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (999959764670355093550531382016015775794148253931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6999718352692485654853719674112110430559037777517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 999959764670355093550531382016015775794148253931 + (160935577614916648682108567349565417798900 : Int) * 7) * (6999718352692485654853719674112110430559037777517 : Int) = (999960891219398397967072156775987222752072846231 : Int) * 7 * 999959764670355093550531382016015775794148253931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH4)) = N3.frac (999960891219398397967072156775987222752072846231) (6999718352692485654853719674112110430559037777517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6999718352692485654853719674112110430559037777517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6999718352692485654853719674112110430559037777517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (999960891219398397967072156775987222752072846231 : Int) * 6999718352692485654853719674112110430559037777517 = (999960891219398397967072156775987222752072846231 : Int) * 6999718352692485654853719674112110430559037777517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH4)) = q11EdgeS004G035082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 3 2 q11EdgeS004G035082P04LogH4 q11EdgeS004G035082P04LogH3 q11EdgeS004G035082P04LogH4_exact hBridge32
theorem q11EdgeS004G035082P04LogH2_exact : hsum (q11EdgeS004G035082P04LogY ^ 2) 2 4 = q11EdgeS004G035082P04LogH2 := by
  have hBridge1 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt2 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge6 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge8 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogH2 = N3.frac (301493459581374149805879053277917702864880681554694439538188949734311584) (1507465738241477036481037547007251933507729880813796018325347073587412295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P04LogH3 = N3.frac (999960891219398397967072156775987222752072846231) (6999718352692485654853719674112110430559037777517) := rfl
  have hInt19 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6999718352692485654853719674112110430559037777517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301493147648295407296207509401450386701545976162759203665069414717482459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436723389958755025 : Int) * (999960891219398397967072156775987222752072846231 : Int) * (301493147648295407296207509401450386701545976162759203665069414717482459 : Int) = (62386615748501934308775293463232666941078387047174623907003365825 : Int) * 301505278812578110804689 * 6999718352692485654853719674112110430559037777517 := rfl
  have hBridge23 : ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH3) = N3.frac (62386615748501934308775293463232666941078387047174623907003365825) (301493147648295407296207509401450386701545976162759203665069414717482459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301493147648295407296207509401450386701545976162759203665069414717482459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1507465738241477036481037547007251933507729880813796018325347073587412295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 301493147648295407296207509401450386701545976162759203665069414717482459 + (62386615748501934308775293463232666941078387047174623907003365825 : Int) * 5) * (1507465738241477036481037547007251933507729880813796018325347073587412295 : Int) = (301493459581374149805879053277917702864880681554694439538188949734311584 : Int) * 5 * 301493147648295407296207509401450386701545976162759203665069414717482459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH3)) = N3.frac (301493459581374149805879053277917702864880681554694439538188949734311584) (1507465738241477036481037547007251933507729880813796018325347073587412295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1507465738241477036481037547007251933507729880813796018325347073587412295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1507465738241477036481037547007251933507729880813796018325347073587412295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301493459581374149805879053277917702864880681554694439538188949734311584 : Int) * 1507465738241477036481037547007251933507729880813796018325347073587412295 = (301493459581374149805879053277917702864880681554694439538188949734311584 : Int) * 1507465738241477036481037547007251933507729880813796018325347073587412295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH3)) = q11EdgeS004G035082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 2 3 q11EdgeS004G035082P04LogH3 q11EdgeS004G035082P04LogH2 q11EdgeS004G035082P04LogH3_exact hBridge32
theorem q11EdgeS004G035082P04LogH1_exact : hsum (q11EdgeS004G035082P04LogY ^ 2) 1 5 = q11EdgeS004G035082P04LogH1 := by
  have hBridge1 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt2 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge6 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge8 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogH1 = N3.frac (30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337) (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P04LogH2 = N3.frac (301493459581374149805879053277917702864880681554694439538188949734311584) (1507465738241477036481037547007251933507729880813796018325347073587412295) := rfl
  have hInt19 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1507465738241477036481037547007251933507729880813796018325347073587412295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436723389958755025 : Int) * (301493459581374149805879053277917702864880681554694439538188949734311584 : Int) * (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) = (26333849143754121871698810960626618986138403897471438792112315859423307900736364415141920 : Int) * 301505278812578110804689 * 1507465738241477036481037547007251933507729880813796018325347073587412295 := rfl
  have hBridge23 : ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH2) = N3.frac (26333849143754121871698810960626618986138403897471438792112315859423307900736364415141920) (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 + (26333849143754121871698810960626618986138403897471438792112315859423307900736364415141920 : Int) * 3) * (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) = (30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337 : Int) * 3 * 90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH2)) = N3.frac (30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337) (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337 : Int) * 90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 = (30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337 : Int) * 90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH2)) = q11EdgeS004G035082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 1 4 q11EdgeS004G035082P04LogH2 q11EdgeS004G035082P04LogH1 q11EdgeS004G035082P04LogH2_exact hBridge32
theorem q11EdgeS004G035082P04LogH0_exact : hsum (q11EdgeS004G035082P04LogY ^ 2) 0 6 = q11EdgeS004G035082P04LogH0 := by
  have hBridge1 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt2 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge6 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge8 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P04LogH0 = N3.frac (27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364) (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P04LogH1 = N3.frac (30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337) (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251) := rfl
  have hInt19 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436723389958755025 : Int) * (30300618181109505533980978278198828494843264001800284325110668407447045799607142320353992625337 : Int) * (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) = (13232988689900028978659526001159948374736694047232088220753540550084093696391248644528810064547732115447791068425 : Int) * 301505278812578110804689 * 90901775541781085339577319738163603604672833590189160561015628885393559128897724751968732450251 := rfl
  have hBridge23 : ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH1) = N3.frac (13232988689900028978659526001159948374736694047232088220753540550084093696391248644528810064547732115447791068425) (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 + (13232988689900028978659526001159948374736694047232088220753540550084093696391248644528810064547732115447791068425 : Int) * 1) * (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) = (27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364 : Int) * 1 * 27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH1)) = N3.frac (27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364) (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364 : Int) * 27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 = (27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364 : Int) * 27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P04LogY ^ 2) * q11EdgeS004G035082P04LogH1)) = q11EdgeS004G035082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 0 5 q11EdgeS004G035082P04LogH1 q11EdgeS004G035082P04LogH0 q11EdgeS004G035082P04LogH1_exact hBridge32
theorem q11EdgeS004G035082P04LogP0_exact : (q11EdgeS004G035082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P04LogP0 := by
  have hBridge1 : q11EdgeS004G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P04LogP1_exact : (q11EdgeS004G035082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P04LogP1 := by
  have hBridge1 : q11EdgeS004G035082P04LogP1 = N3.frac (436723389958755025) (301505278812578110804689) := rfl
  have hBridge2 : q11EdgeS004G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt4 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge8 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge10 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (436723389958755025 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 1 * 301505278812578110804689 := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogP0 * (q11EdgeS004G035082P04LogY ^ 2)) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436723389958755025 : Int) * 301505278812578110804689 = (436723389958755025 : Int) * 301505278812578110804689 := rfl
  have hBridge19 : (q11EdgeS004G035082P04LogP0 * (q11EdgeS004G035082P04LogY ^ 2)) = q11EdgeS004G035082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 0 q11EdgeS004G035082P04LogP0 q11EdgeS004G035082P04LogP1 q11EdgeS004G035082P04LogP0_exact hBridge19
theorem q11EdgeS004G035082P04LogP2_exact : (q11EdgeS004G035082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P04LogP2 := by
  have hBridge1 : q11EdgeS004G035082P04LogP2 = N3.frac (190727319337066809396770647962750625) (90905433151850463050048307456001434163104386721) := rfl
  have hBridge2 : q11EdgeS004G035082P04LogP1 = N3.frac (436723389958755025) (301505278812578110804689) := rfl
  have hBridge3 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt4 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge8 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge10 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge9.trans hBridge8
  have hInt11 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90905433151850463050048307456001434163104386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436723389958755025 : Int) * (436723389958755025 : Int) * (90905433151850463050048307456001434163104386721 : Int) = (190727319337066809396770647962750625 : Int) * 301505278812578110804689 * 301505278812578110804689 := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogP1 * (q11EdgeS004G035082P04LogY ^ 2)) = N3.frac (190727319337066809396770647962750625) (90905433151850463050048307456001434163104386721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90905433151850463050048307456001434163104386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90905433151850463050048307456001434163104386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190727319337066809396770647962750625 : Int) * 90905433151850463050048307456001434163104386721 = (190727319337066809396770647962750625 : Int) * 90905433151850463050048307456001434163104386721 := rfl
  have hBridge19 : (q11EdgeS004G035082P04LogP1 * (q11EdgeS004G035082P04LogY ^ 2)) = q11EdgeS004G035082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 1 q11EdgeS004G035082P04LogP1 q11EdgeS004G035082P04LogP2 q11EdgeS004G035082P04LogP1_exact hBridge19
theorem q11EdgeS004G035082P04LogP3_exact : (q11EdgeS004G035082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P04LogP3 := by
  have hBridge1 : q11EdgeS004G035082P04LogP3 = N3.frac (83295081458629826138367195303889476218661299540640625) (27408467968026855208746137218313671518322361469341745787733583156134769) := rfl
  have hBridge2 : q11EdgeS004G035082P04LogP2 = N3.frac (190727319337066809396770647962750625) (90905433151850463050048307456001434163104386721) := rfl
  have hBridge3 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt4 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge8 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge10 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge9.trans hBridge8
  have hInt11 : (90905433151850463050048307456001434163104386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27408467968026855208746137218313671518322361469341745787733583156134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190727319337066809396770647962750625 : Int) * (436723389958755025 : Int) * (27408467968026855208746137218313671518322361469341745787733583156134769 : Int) = (83295081458629826138367195303889476218661299540640625 : Int) * 90905433151850463050048307456001434163104386721 * 301505278812578110804689 := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogP2 * (q11EdgeS004G035082P04LogY ^ 2)) = N3.frac (83295081458629826138367195303889476218661299540640625) (27408467968026855208746137218313671518322361469341745787733583156134769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27408467968026855208746137218313671518322361469341745787733583156134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27408467968026855208746137218313671518322361469341745787733583156134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83295081458629826138367195303889476218661299540640625 : Int) * 27408467968026855208746137218313671518322361469341745787733583156134769 = (83295081458629826138367195303889476218661299540640625 : Int) * 27408467968026855208746137218313671518322361469341745787733583156134769 := rfl
  have hBridge19 : (q11EdgeS004G035082P04LogP2 * (q11EdgeS004G035082P04LogY ^ 2)) = q11EdgeS004G035082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 2 q11EdgeS004G035082P04LogP2 q11EdgeS004G035082P04LogP3 q11EdgeS004G035082P04LogP2_exact hBridge19
theorem q11EdgeS004G035082P04LogP4_exact : (q11EdgeS004G035082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P04LogP4 := by
  have hBridge1 : q11EdgeS004G035082P04LogP4 = N3.frac (36376910341503458873874179884575390728409105147792236688697515937890625) (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841) := rfl
  have hBridge2 : q11EdgeS004G035082P04LogP3 = N3.frac (83295081458629826138367195303889476218661299540640625) (27408467968026855208746137218313671518322361469341745787733583156134769) := rfl
  have hBridge3 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt4 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge8 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge10 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge9.trans hBridge8
  have hInt11 : (27408467968026855208746137218313671518322361469341745787733583156134769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83295081458629826138367195303889476218661299540640625 : Int) * (436723389958755025 : Int) * (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 : Int) = (36376910341503458873874179884575390728409105147792236688697515937890625 : Int) * 27408467968026855208746137218313671518322361469341745787733583156134769 * 301505278812578110804689 := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogP3 * (q11EdgeS004G035082P04LogY ^ 2)) = N3.frac (36376910341503458873874179884575390728409105147792236688697515937890625) (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36376910341503458873874179884575390728409105147792236688697515937890625 : Int) * 8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 = (36376910341503458873874179884575390728409105147792236688697515937890625 : Int) * 8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 := rfl
  have hBridge19 : (q11EdgeS004G035082P04LogP3 * (q11EdgeS004G035082P04LogY ^ 2)) = q11EdgeS004G035082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 3 q11EdgeS004G035082P04LogP3 q11EdgeS004G035082P04LogP4 q11EdgeS004G035082P04LogP3_exact hBridge19
theorem q11EdgeS004G035082P04LogP5_exact : (q11EdgeS004G035082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P04LogP5 := by
  have hBridge1 : q11EdgeS004G035082P04LogP5 = N3.frac (15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625) (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449) := rfl
  have hBridge2 : q11EdgeS004G035082P04LogP4 = N3.frac (36376910341503458873874179884575390728409105147792236688697515937890625) (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841) := rfl
  have hBridge3 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt4 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge8 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge10 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge9.trans hBridge8
  have hInt11 : (8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36376910341503458873874179884575390728409105147792236688697515937890625 : Int) * (436723389958755025 : Int) * (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 : Int) = (15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625 : Int) * 8263797776525553212688847248923963964061166690017196414637784444126687193536156795633521131841 * 301505278812578110804689 := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogP4 * (q11EdgeS004G035082P04LogY ^ 2)) = N3.frac (15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625) (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625 : Int) * 2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 = (15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625 : Int) * 2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 := rfl
  have hBridge19 : (q11EdgeS004G035082P04LogP4 * (q11EdgeS004G035082P04LogY ^ 2)) = q11EdgeS004G035082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 4 q11EdgeS004G035082P04LogP4 q11EdgeS004G035082P04LogP5 q11EdgeS004G035082P04LogP4_exact hBridge19
theorem q11EdgeS004G035082P04LogP6_exact : (q11EdgeS004G035082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P04LogP6 := by
  have hBridge1 : q11EdgeS004G035082P04LogP6 = N3.frac (6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625) (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361) := rfl
  have hBridge2 : q11EdgeS004G035082P04LogP5 = N3.frac (15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625) (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449) := rfl
  have hBridge3 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hInt4 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge8 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge10 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge9.trans hBridge8
  have hInt11 : (2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15886647600567083498511362648995104647000578830801811290777291737555211371798349619140625 : Int) * (436723389958755025 : Int) * (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 : Int) = (6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625 : Int) * 2491578652662099980816667582552057360620954047392281021421513960858887273400486964563748271713554686475963086570002449 * 301505278812578110804689 := rfl
  have hBridge15 : (q11EdgeS004G035082P04LogP5 * (q11EdgeS004G035082P04LogY ^ 2)) = N3.frac (6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625) (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625 : Int) * 751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 = (6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625 : Int) * 751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 := rfl
  have hBridge19 : (q11EdgeS004G035082P04LogP5 * (q11EdgeS004G035082P04LogY ^ 2)) = q11EdgeS004G035082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04LogY ^ 2) 5 q11EdgeS004G035082P04LogP5 q11EdgeS004G035082P04LogP6 q11EdgeS004G035082P04LogP5_exact hBridge19
def q11EdgeS004G035082P04LogPositive : QI := ⟨((379738400041 : Rat) / 549755813888), ((189869200021 : Rat) / 274877906944)⟩
theorem q11EdgeS004G035082P04LogPositive_exact : logPos q11EdgeS004G035082P04LogArgument q11EdgeS004G035082P04LogK = q11EdgeS004G035082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P04LogArgument q11EdgeS004G035082P04LogK q11EdgeS004G035082P04LogDown q11EdgeS004G035082P04LogUp q11EdgeS004G035082P04LogY q11EdgeS004G035082P04LogH0 q11EdgeS004G035082P04LogP6 q11EdgeS004G035082P04LogPositive
    q11EdgeS004G035082P04LogDown_exact q11EdgeS004G035082P04LogUp_exact q11EdgeS004G035082P04LogY_exact q11EdgeS004G035082P04LogH0_exact q11EdgeS004G035082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P04LogDown = N3.frac (274217056439) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G035082P04LogUp = N3.frac (1096868225757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082P04LogY = N3.frac (-660850505) (549094963383) := rfl
  have hBridge7 : q11EdgeS004G035082P04LogH0 = N3.frac (27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364) (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939) := rfl
  have hBridge8 : q11EdgeS004G035082P04LogP6 = N3.frac (6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625) (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (274217056439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274217056438 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (549094963383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549094963382 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-660850505 : Int) * 1 < (0 : Int) * 549094963383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660850504 rfl
  have hBridge16 : q11EdgeS004G035082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082P04LogY) = N3.frac (660850505) (549094963383) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-660850505) (549094963383))
  have hInt18 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-660850505 : Int) * (27407378412271789689012322067598632126778869258009138467724874322988310091499053001449875517659166098967709400061095364 : Int) * (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 : Int) = (-18112179864475910413237585989595200178291039772484314451010909397408357833063745383029915968032196334381690735723621902152558820 : Int) * 549094963383 * 27407365179283099788983343408072630966830494521315091235636653569447760007405356610201230988849101551235593952270026939 := rfl
  have hBridge22 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0) = N3.frac (-18112179864475910413237585989595200178291039772484314451010909397408357833063745383029915968032196334381690735723621902152558820) (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18112179864475910413237585989595200178291039772484314451010909397408357833063745383029915968032196334381690735723621902152558820 : Int) * (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 : Int) = (-36224359728951820826475171979190400356582079544968628902021818794816715666127490766059831936064392668763381471447243804305117640 : Int) * 1 * 15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) = N3.frac (-36224359728951820826475171979190400356582079544968628902021818794816715666127490766059831936064392668763381471447243804305117640) (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412493378662020634034175827018856398134876379443975019314303145658760067203526165609957753623456132976457782453102087058840158333220311919388547742370263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (660850505 : Int) * (6938070595199778244763742904869508505169109252662080746186584646001275094175154387926764001636035400390625 : Int) * (412493378662020634034175827018856398134876379443975019314303145658760067203526165609957753623456132976457782453102087058840158333220311919388547742370263 : Int) = (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625 : Int) * 549094963383 * 751224116354354169281385631986002576177770169725430616105402554367250476637261072558567183275226842286742852269215907266901054872720090683361 := rfl
  have hBridge32 : ((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) = N3.frac (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625) (412493378662020634034175827018856398134876379443975019314303145658760067203526165609957753623456132976457782453102087058840158333220311919388547742370263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (549094963383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-660850505 : Int) * (-660850505 : Int) * (301505278812578110804689 : Int) = (436723389958755025 : Int) * 549094963383 * 549094963383 := rfl
  have hBridge37 : (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) = N3.frac (436723389958755025) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082P04LogY ^ 2) = (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogY) := pow_two q11EdgeS004G035082P04LogY
  have hBridge39 : (q11EdgeS004G035082P04LogY ^ 2) = N3.frac (436723389958755025) (301505278812578110804689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 301505278812578110804689 - (436723389958755025 : Int) * 1) * (301505278812578110804689 : Int) = (301504842089188152049664 : Int) * 1 * 301505278812578110804689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2)) = N3.frac (301504842089188152049664) (301505278812578110804689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (412493378662020634034175827018856398134876379443975019314303145658760067203526165609957753623456132976457782453102087058840158333220311919388547742370263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (301505278812578110804689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (412492781174947192775482214187283963279984042874260767407204316947706345469287928019612292424216348804969698493276479117689398928604588076523199123161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (301504842089188152049664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625 : Int) * 301505278812578110804689 * (412492781174947192775482214187283963279984042874260767407204316947706345469287928019612292424216348804969698493276479117689398928604588076523199123161088 : Int) = (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625 : Int) * 412493378662020634034175827018856398134876379443975019314303145658760067203526165609957753623456132976457782453102087058840158333220311919388547742370263 * (301504842089188152049664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))) = N3.frac (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625) (412492781174947192775482214187283963279984042874260767407204316947706345469287928019612292424216348804969698493276479117689398928604588076523199123161088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (412492781174947192775482214187283963279984042874260767407204316947706345469287928019612292424216348804969698493276479117689398928604588076523199123161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625 : Int) * (206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 : Int) = (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625 : Int) * 1 * 412492781174947192775482214187283963279984042874260767407204316947706345469287928019612292424216348804969698493276479117689398928604588076523199123161088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2)))) = N3.frac (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625) (206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G035082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G035082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1096868225757 : Int) * 274877906944 - (274217056439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G035082P04LogUp - q11EdgeS004G035082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1096868225756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274217056439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1096868225756 : Int) = (1 : Int) * 1099511627776 * (274217056439 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082P04LogUp - q11EdgeS004G035082P04LogDown) / q11EdgeS004G035082P04LogDown) = N3.frac (1) (1096868225756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2268710296462209560265152178030061798039912235808434220739623743212384900081083604107867608333189918427333341713020635147291694107325234420877595177385984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36224359728951820826475171979190400356582079544968628902021818794816715666127490766059831936064392668763381471447243804305117640 : Int) * 206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 - (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625 : Int) * 15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637) * (2268710296462209560265152178030061798039912235808434220739623743212384900081083604107867608333189918427333341713020635147291694107325234420877595177385984 : Int) = (-5460909929929782633653093271317862770265432401375367871492847780380138873997448316678228137697066786204688890093549128239736044285438967381844334908355 : Int) * 15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 * 206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) = N3.frac (-5460909929929782633653093271317862770265432401375367871492847780380138873997448316678228137697066786204688890093549128239736044285438967381844334908355) (2268710296462209560265152178030061798039912235808434220739623743212384900081083604107867608333189918427333341713020635147291694107325234420877595177385984) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2268710296462209560265152178030061798039912235808434220739623743212384900081083604107867608333189918427333341713020635147291694107325234420877595177385984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1081805370551209240086151207938223742504078023819176779146015044790451478996793558172162822882266005719820662361631696294446799329435937128485486592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5460909929929782633653093271317862770265432401375367871492847780380138873997448316678228137697066786204688890093549128239736044285438967381844334908355 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2268710296462209560265152178030061798039912235808434220739623743212384900081083604107867608333189918427333341713020635147291694107325234420877595177385984) * (1081805370551209240086151207938223742504078023819176779146015044790451478996793558172162822882266005719820662361631696294446799329435937128485486592000000000000000000000 : Int) = (747246377739986629277821981368657862022621004260933806154705443839391942585471172159827998868285887607732414409008613329702529301112068958649033489956237515167895227489 : Int) * 2268710296462209560265152178030061798039912235808434220739623743212384900081083604107867608333189918427333341713020635147291694107325234420877595177385984 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) + ((q11EdgeS004G035082P04LogK : Rat) * L2.lo)) = N3.frac (747246377739986629277821981368657862022621004260933806154705443839391942585471172159827998868285887607732414409008613329702529301112068958649033489956237515167895227489) (1081805370551209240086151207938223742504078023819176779146015044790451478996793558172162822882266005719820662361631696294446799329435937128485486592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36224359728951820826475171979190400356582079544968628902021818794816715666127490766059831936064392668763381471447243804305117640 : Int) * 206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 + (4585027456563424028940133104373181654742800960021908655468181287535188876629573335714367893496994820546021728515625 : Int) * 15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637) * (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 : Int) = (-1820303309976594211217697757105954223131609452326679744936639828056714156551942398732079239132359486810177868080978580841214129117184305123122102521535 : Int) * 15049246179542962908822543975452555727336262276749292135037212516408574028797616096716501934083622297588156959627966691798628574637 * 206246390587473596387741107093641981639992021437130383703602158473853172734643964009806146212108174402484849246638239558844699464302294038261599561580544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) = N3.frac (-1820303309976594211217697757105954223131609452326679744936639828056714156551942398732079239132359486810177868080978580841214129117184305123122102521535) (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1096868225756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1820303309976594211217697757105954223131609452326679744936639828056714156551942398732079239132359486810177868080978580841214129117184305123122102521535 : Int) * 1096868225756 + (1 : Int) * 756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328) * (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 : Int) = (-1820303309287143329398071411289059756549310213409061188419128245004609159208191051236818190191980299712472209442498433443700430255825146235473995091647 : Int) * 756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 * 1096868225756 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) + ((q11EdgeS004G035082P04LogUp - q11EdgeS004G035082P04LogDown) / q11EdgeS004G035082P04LogDown)) = N3.frac (-1820303309287143329398071411289059756549310213409061188419128245004609159208191051236818190191980299712472209442498433443700430255825146235473995091647) (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (360601790183736413362050402646074580834692674606392259715338348263483826332264519390720940960755335239940220787210565431482266443145312376161828864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1820303309287143329398071411289059756549310213409061188419128245004609159208191051236818190191980299712472209442498433443700430255825146235473995091647 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328) * (360601790183736413362050402646074580834692674606392259715338348263483826332264519390720940960755335239940220787210565431482266443145312376161828864000000000000000000000 : Int) = (249082125913657632225508771452133888517593755446593618321296088892593898263632224169335010202698023360491814329271392060589518042265059440071018842898916030221026644277 : Int) * 756236765487403186755050726010020599346637411936144740246541247737461633360361201369289202777729972809111113904340211715763898035775078140292531725795328 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) + ((q11EdgeS004G035082P04LogUp - q11EdgeS004G035082P04LogDown) / q11EdgeS004G035082P04LogDown)) + ((q11EdgeS004G035082P04LogK : Rat) * L2.hi)) = N3.frac (249082125913657632225508771452133888517593755446593618321296088892593898263632224169335010202698023360491814329271392060589518042265059440071018842898916030221026644277) (360601790183736413362050402646074580834692674606392259715338348263483826332264519390720940960755335239940220787210565431482266443145312376161828864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1081805370551209240086151207938223742504078023819176779146015044790451478996793558172162822882266005719820662361631696294446799329435937128485486592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (759476800082 : Int) * 1081805370551209240086151207938223742504078023819176779146015044790451478996793558172162822882266005719820662361631696294446799329435937128485486592000000000000000000000 ≤ (747246377739986629277821981368657862022621004260933806154705443839391942585471172159827998868285887607732414409008613329702529301112068958649033489956237515167895227489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 857800665472504662485385528956520763020604237652694978376392405641139410430075100142187857289947837769879686613687340623277707366266998560045356762729971512252211134464 rfl
  have hInt115 : (747246377739986629277821981368657862022621004260933806154705443839391942585471172159827998868285887607732414409008613329702529301112068958649033489956237515167895227489 : Int) * 1099511627776 < ((759476800082 : Int)+1) * 1081805370551209240086151207938223742504078023819176779146015044790451478996793558172162822882266005719820662361631696294446799329435937128485486592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224004705078704577600765678981702979483473786166481800769622639149312068566718458029974965592318167949940975747944355671169091963168938568440129829270028487747788865535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) + ((q11EdgeS004G035082P04LogK : Rat) * L2.lo))) = N3.frac (759476800082) 1099511627776 := root129_rdn_cert (759476800082 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (360601790183736413362050402646074580834692674606392259715338348263483826332264519390720940960755335239940220787210565431482266443145312376161828864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((759476800084 : Int)-1) * 360601790183736413362050402646074580834692674606392259715338348263483826332264519390720940960755335239940220787210565431482266443145312376161828864000000000000000000000 < (249082125913657632225508771452133888517593755446593618321296088892593898263632224169335010202698023360491814329271392060589518042265059440071018842898916030221026644277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286802589297699259699252399374113962993470169117282051548974130318455252652221488140845681372304521421550443177015895013764377773038053998768187302261014710871184637951 rfl
  have hInt119 : (249082125913657632225508771452133888517593755446593618321296088892593898263632224169335010202698023360491814329271392060589518042265059440071018842898916030221026644277 : Int) * 1099511627776 ≤ (759476800084 : Int) * 360601790183736413362050402646074580834692674606392259715338348263483826332264519390720940960755335239940220787210565431482266443145312376161828864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73799200886037153662798003271960617841222505489110208166364217945028573680043031249875259588450813818389777610194670417717888670107258377393641561738985289128815362048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) + ((q11EdgeS004G035082P04LogUp - q11EdgeS004G035082P04LogDown) / q11EdgeS004G035082P04LogDown)) + ((q11EdgeS004G035082P04LogK : Rat) * L2.hi))) = N3.frac (759476800084) 1099511627776 := root129_rup_cert (759476800084 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082P04LogPositive.lo = N3.frac (379738400041) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G035082P04LogPositive.hi = N3.frac (189869200021) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (759476800082 : Int) * 549755813888 = (379738400041 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) + ((q11EdgeS004G035082P04LogK : Rat) * L2.lo))) = q11EdgeS004G035082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (759476800084 : Int) * 274877906944 = (189869200021 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082P04LogY * q11EdgeS004G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P04LogY) * q11EdgeS004G035082P04LogP6) / ((1 : Rat) - (q11EdgeS004G035082P04LogY ^ 2))))) + ((q11EdgeS004G035082P04LogUp - q11EdgeS004G035082P04LogDown) / q11EdgeS004G035082P04LogDown)) + ((q11EdgeS004G035082P04LogK : Rat) * L2.hi))) = q11EdgeS004G035082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082P04LogValue : QI := ⟨((379738400041 : Rat) / 549755813888), ((189869200021 : Rat) / 274877906944)⟩
theorem q11EdgeS004G035082P04LogValue_exact : logI q11EdgeS004G035082P04LogArgument = q11EdgeS004G035082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P04LogArgument q11EdgeS004G035082P04LogK q11EdgeS004G035082P04LogPositive q11EdgeS004G035082P04LogValue q11EdgeS004G035082P04LogK_exact q11EdgeS004G035082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P04LogArgument = N3.frac (2217280148257427532726016087037143241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (2217280148257427532726016087037143241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217280148257427532726016087037143240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P04LogPositive.lo = N3.frac (379738400041) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G035082P04LogPositive.hi = N3.frac (189869200021) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G035082P04LogValue.lo = N3.frac (379738400041) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G035082P04LogValue.hi = N3.frac (189869200021) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (379738400041 : Int) * 549755813888 = (379738400041 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G035082P04LogPositive.lo = q11EdgeS004G035082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (189869200021 : Int) * 274877906944 = (189869200021 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G035082P04LogPositive.hi = q11EdgeS004G035082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P04AtanMagnitude : Rat := ((1048363923141676579 : Rat) / 1057456019375000000)
def q11EdgeS004G035082P04AtanReduced : Rat := ((1048363923141676579 : Rat) / 1057456019375000000)
def q11EdgeS004G035082P04AtanRatio : Rat := ((1021087634441706316 : Rat) / 7374915846925029737)
def q11EdgeS004G035082P04AtanDown : Rat := ((152231937333 : Rat) / 1099511627776)
def q11EdgeS004G035082P04AtanUp : Rat := ((76115968667 : Rat) / 549755813888)
def q11EdgeS004G035082P04AtanIndex : Nat := 3
theorem q11EdgeS004G035082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P04AtanArgument = q11EdgeS004G035082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P04AtanArgument = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (1048363923141676579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048363923141676579 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P04AtanMagnitude = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1048363923141676579 : Int) * 1057456019375000000 = (1048363923141676579 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082P04AtanArgument = q11EdgeS004G035082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P04AtanMagnitude = q11EdgeS004G035082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P04AtanMagnitude = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1048363923141676579 : Int) * 1 ≤ (1 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9092096233323421 rfl
  have hBridge6 : q11EdgeS004G035082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P04AtanReduced = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1048363923141676579 : Int) * 1057456019375000000 = (1048363923141676579 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082P04AtanMagnitude = q11EdgeS004G035082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P04AtanIndex_exact : atIdx q11EdgeS004G035082P04AtanReduced = q11EdgeS004G035082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P04AtanReduced = N3.frac (1048363923141676579) (1057456019375000000) := rfl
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
  have hInt12 : (1 : Int) * 1057456019375000000 ≤ (1048363923141676579 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7329455365758412632 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 1057456019375000000 ≤ (1048363923141676579 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5214543327008412632 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 1057456019375000000 ≤ (1048363923141676579 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3099631288258412632 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G035082P04AtanIndex]
theorem q11EdgeS004G035082P04AtanRatio_exact : (q11EdgeS004G035082P04AtanReduced - (q11EdgeS004G035082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P04AtanReduced * ((q11EdgeS004G035082P04AtanIndex : Rat) / 4)) = q11EdgeS004G035082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P04AtanReduced = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G035082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1048363923141676579 : Int) * 4 - (3 : Int) * 1057456019375000000) * (1057456019375000000 : Int) = (255271908610426579 : Int) * 1057456019375000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082P04AtanReduced - ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (255271908610426579) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1048363923141676579 : Int) * (3 : Int) * (4229824077500000000 : Int) = (3145091769425029737 : Int) * 1057456019375000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082P04AtanReduced * ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3145091769425029737) (4229824077500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4229824077500000000 + (3145091769425029737 : Int) * 1) * (4229824077500000000 : Int) = (7374915846925029737 : Int) * 1 * 4229824077500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P04AtanReduced * ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7374915846925029737) (4229824077500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7374915846925029737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7374915846925029737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (255271908610426579 : Int) * 4229824077500000000 * (7374915846925029737 : Int) = (1021087634441706316 : Int) * 1057456019375000000 * (7374915846925029737 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P04AtanReduced - ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P04AtanReduced * ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1021087634441706316) (7374915846925029737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P04AtanRatio = N3.frac (1021087634441706316) (7374915846925029737) := rfl
  have hInt35 : (7374915846925029737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7374915846925029737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1021087634441706316 : Int) * 7374915846925029737 = (1021087634441706316 : Int) * 7374915846925029737 := rfl
  have hBridge38 : ((q11EdgeS004G035082P04AtanReduced - ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P04AtanReduced * ((q11EdgeS004G035082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P04AtanDown_exact : rdn q11EdgeS004G035082P04AtanRatio = q11EdgeS004G035082P04AtanDown := by
  have hBridge1 : q11EdgeS004G035082P04AtanRatio = N3.frac (1021087634441706316) (7374915846925029737) := rfl
  have hInt2 : 0 < (7374915846925029737 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (152231937333 : Int) * 7374915846925029737 ≤ (1021087634441706316 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1706004815954761795 rfl
  have hInt4 : (1021087634441706316 : Int) * 1099511627776 < ((152231937333 : Int)+1) * 7374915846925029737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5668911030970267941 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P04AtanRatio) = N3.frac (152231937333) 1099511627776 := root129_rdn_cert (152231937333 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (152231937333 : Int) * 1099511627776 = (152231937333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P04AtanRatio) = q11EdgeS004G035082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P04AtanUp_exact : rup q11EdgeS004G035082P04AtanRatio = q11EdgeS004G035082P04AtanUp := by
  have hBridge1 : q11EdgeS004G035082P04AtanRatio = N3.frac (1021087634441706316) (7374915846925029737) := rfl
  have hInt2 : 0 < (7374915846925029737 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((152231937334 : Int)-1) * 7374915846925029737 < (1021087634441706316 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1706004815954761794 rfl
  have hInt4 : (1021087634441706316 : Int) * 1099511627776 ≤ (152231937334 : Int) * 7374915846925029737 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5668911030970267942 rfl
  have hBridge5 : (rup q11EdgeS004G035082P04AtanRatio) = N3.frac (152231937334) 1099511627776 := root129_rup_cert (152231937334 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P04AtanUp = N3.frac (76115968667) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (152231937334 : Int) * 549755813888 = (76115968667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P04AtanRatio) = q11EdgeS004G035082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P04AtanH0 : Rat := ((141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G035082P04AtanH1 : Rat := ((116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G035082P04AtanH2 : Rat := ((19173104451248864907491444456519189700247937144568850857743184154576995251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G035082P04AtanH3 : Rat := ((15840582188815688865775422939303812918642613544791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G035082P04AtanH4 : Rat := ((13089612951063494969391935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P04AtanP1 : Rat := ((23174562744158439152889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082P04AtanP2 : Rat := ((537060358382936325715489781700000183917046321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082P04AtanP3 : Rat := ((12446138972745575647482893820016305634835413220639825844946213971369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082P04AtanP4 : Rat := ((288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082P04AtanP5 : Rat := ((6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082P04AtanP6 : Rat := ((154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082P04AtanH6_exact : hsum (-q11EdgeS004G035082P04AtanDown ^ 2) 6 0 = q11EdgeS004G035082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge8 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (-23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P04AtanH5_exact : hsum (-q11EdgeS004G035082P04AtanDown ^ 2) 5 1 = q11EdgeS004G035082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge8 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (-23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23174562744158439152889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH6)) = q11EdgeS004G035082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P04AtanDown ^ 2) 5 0 q11EdgeS004G035082P04AtanH6 q11EdgeS004G035082P04AtanH5 q11EdgeS004G035082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bafc5aeda537ac21 : q11EdgeS004G035082P04AtanH4 = N3.frac (13089612951063494969391935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanH4_exact : hsum (-q11EdgeS004G035082P04AtanDown ^ 2) 4 2 = q11EdgeS004G035082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge8 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (-23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P04AtanH4 = N3.frac (13089612951063494969391935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bafc5aeda537ac21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23174562744158439152889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-23174562744158439152889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH5) = N3.frac (-23174562744158439152889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-23174562744158439152889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13089612951063494969391935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH5)) = N3.frac (13089612951063494969391935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13089612951063494969391935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13089612951063494969391935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH5)) = q11EdgeS004G035082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P04AtanDown ^ 2) 4 1 q11EdgeS004G035082P04AtanH5 q11EdgeS004G035082P04AtanH4 q11EdgeS004G035082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d859bb17139bf9bd : q11EdgeS004G035082P04AtanH3 = N3.frac (15840582188815688865775422939303812918642613544791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanH3_exact : hsum (-q11EdgeS004G035082P04AtanDown ^ 2) 3 3 = q11EdgeS004G035082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge8 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (-23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P04AtanH3 = N3.frac (15840582188815688865775422939303812918642613544791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d859bb17139bf9bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P04AtanH4 = N3.frac (13089612951063494969391935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bafc5aeda537ac21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23174562744158439152889 : Int) * (13089612951063494969391935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-33705117403463319209301460082185756796092061135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH4) = N3.frac (-33705117403463319209301460082185756796092061135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-33705117403463319209301460082185756796092061135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15840582188815688865775422939303812918642613544791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH4)) = N3.frac (15840582188815688865775422939303812918642613544791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15840582188815688865775422939303812918642613544791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15840582188815688865775422939303812918642613544791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH4)) = q11EdgeS004G035082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P04AtanDown ^ 2) 3 2 q11EdgeS004G035082P04AtanH4 q11EdgeS004G035082P04AtanH3 q11EdgeS004G035082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_924414f2207dff74 : q11EdgeS004G035082P04AtanH2 = N3.frac (19173104451248864907491444456519189700247937144568850857743184154576995251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanH2_exact : hsum (-q11EdgeS004G035082P04AtanDown ^ 2) 2 4 = q11EdgeS004G035082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge8 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (-23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P04AtanH2 = N3.frac (19173104451248864907491444456519189700247937144568850857743184154576995251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_924414f2207dff74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P04AtanH3 = N3.frac (15840582188815688865775422939303812918642613544791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d859bb17139bf9bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23174562744158439152889 : Int) * (15840582188815688865775422939303812918642613544791 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-52442652262672543584965610330582794770877144212591536318896811928364457 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH3) = N3.frac (-52442652262672543584965610330582794770877144212591536318896811928364457) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-52442652262672543584965610330582794770877144212591536318896811928364457 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19173104451248864907491444456519189700247937144568850857743184154576995251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH3)) = N3.frac (19173104451248864907491444456519189700247937144568850857743184154576995251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19173104451248864907491444456519189700247937144568850857743184154576995251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19173104451248864907491444456519189700247937144568850857743184154576995251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH3)) = q11EdgeS004G035082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P04AtanDown ^ 2) 2 3 q11EdgeS004G035082P04AtanH3 q11EdgeS004G035082P04AtanH2 q11EdgeS004G035082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce43e63b2fe3ff16 : q11EdgeS004G035082P04AtanH1 = N3.frac (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanH1_exact : hsum (-q11EdgeS004G035082P04AtanDown ^ 2) 1 5 = q11EdgeS004G035082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge8 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (-23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P04AtanH1 = N3.frac (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce43e63b2fe3ff16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P04AtanH2 = N3.frac (19173104451248864907491444456519189700247937144568850857743184154576995251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_924414f2207dff74
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-23174562744158439152889 : Int) * (19173104451248864907491444456519189700247937144568850857743184154576995251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-444328312105770279384948420554860685358140267123059010025202845685628182367054235503695415930139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH2) = N3.frac (-444328312105770279384948420554860685358140267123059010025202845685628182367054235503695415930139) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-444328312105770279384948420554860685358140267123059010025202845685628182367054235503695415930139 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH2)) = N3.frac (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH2)) = q11EdgeS004G035082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P04AtanDown ^ 2) 1 4 q11EdgeS004G035082P04AtanH2 q11EdgeS004G035082P04AtanH1 q11EdgeS004G035082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fcc445857ffc883f : q11EdgeS004G035082P04AtanH0 = N3.frac (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanH0_exact : hsum (-q11EdgeS004G035082P04AtanDown ^ 2) 0 6 = q11EdgeS004G035082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge8 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (-23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P04AtanH0 = N3.frac (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcc445857ffc883f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P04AtanH1 = N3.frac (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce43e63b2fe3ff16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-23174562744158439152889 : Int) * (116146302039332743693571348577660784247074327928246725317011679893165200370834067544751828533721263 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-897213254704164648775547113374434867581932240230029039321730290599738584431472698098758058862541872337014082626855726269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH1) = N3.frac (-897213254704164648775547113374434867581932240230029039321730290599738584431472698098758058862541872337014082626855726269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-897213254704164648775547113374434867581932240230029039321730290599738584431472698098758058862541872337014082626855726269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH1)) = N3.frac (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P04AtanDown ^ 2)) * q11EdgeS004G035082P04AtanH1)) = q11EdgeS004G035082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P04AtanDown ^ 2) 0 5 q11EdgeS004G035082P04AtanH1 q11EdgeS004G035082P04AtanH0 q11EdgeS004G035082P04AtanH1_exact hBridge33
theorem q11EdgeS004G035082P04AtanP0_exact : (q11EdgeS004G035082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f0438fb4ab4624a : q11EdgeS004G035082P04AtanP1 = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanP1_exact : (q11EdgeS004G035082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P04AtanP1 = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f0438fb4ab4624a
  have hBridge2 : q11EdgeS004G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge10 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23174562744158439152889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04AtanP0 * (q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23174562744158439152889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (23174562744158439152889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P04AtanP0 * (q11EdgeS004G035082P04AtanDown ^ 2)) = q11EdgeS004G035082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04AtanDown ^ 2) 0 q11EdgeS004G035082P04AtanP0 q11EdgeS004G035082P04AtanP1 q11EdgeS004G035082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0861e3fc6cfe1f1 : q11EdgeS004G035082P04AtanP2 = N3.frac (537060358382936325715489781700000183917046321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanP2_exact : (q11EdgeS004G035082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P04AtanP2 = N3.frac (537060358382936325715489781700000183917046321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0861e3fc6cfe1f1
  have hBridge2 : q11EdgeS004G035082P04AtanP1 = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f0438fb4ab4624a
  have hBridge3 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge10 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23174562744158439152889 : Int) * (23174562744158439152889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (537060358382936325715489781700000183917046321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04AtanP1 * (q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (537060358382936325715489781700000183917046321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (537060358382936325715489781700000183917046321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (537060358382936325715489781700000183917046321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P04AtanP1 * (q11EdgeS004G035082P04AtanDown ^ 2)) = q11EdgeS004G035082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04AtanDown ^ 2) 1 q11EdgeS004G035082P04AtanP1 q11EdgeS004G035082P04AtanP2 q11EdgeS004G035082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_89d6685c5361b085 : q11EdgeS004G035082P04AtanP3 = N3.frac (12446138972745575647482893820016305634835413220639825844946213971369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanP3_exact : (q11EdgeS004G035082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P04AtanP3 = N3.frac (12446138972745575647482893820016305634835413220639825844946213971369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89d6685c5361b085
  have hBridge2 : q11EdgeS004G035082P04AtanP2 = N3.frac (537060358382936325715489781700000183917046321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0861e3fc6cfe1f1
  have hBridge3 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge10 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (537060358382936325715489781700000183917046321 : Int) * (23174562744158439152889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12446138972745575647482893820016305634835413220639825844946213971369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04AtanP2 * (q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (12446138972745575647482893820016305634835413220639825844946213971369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12446138972745575647482893820016305634835413220639825844946213971369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12446138972745575647482893820016305634835413220639825844946213971369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P04AtanP2 * (q11EdgeS004G035082P04AtanDown ^ 2)) = q11EdgeS004G035082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04AtanDown ^ 2) 2 q11EdgeS004G035082P04AtanP2 q11EdgeS004G035082P04AtanP3 q11EdgeS004G035082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39c53e80001d3a54 : q11EdgeS004G035082P04AtanP4 = N3.frac (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanP4_exact : (q11EdgeS004G035082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P04AtanP4 = N3.frac (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39c53e80001d3a54
  have hBridge2 : q11EdgeS004G035082P04AtanP3 = N3.frac (12446138972745575647482893820016305634835413220639825844946213971369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89d6685c5361b085
  have hBridge3 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge10 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12446138972745575647482893820016305634835413220639825844946213971369 : Int) * (23174562744158439152889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04AtanP3 * (q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P04AtanP3 * (q11EdgeS004G035082P04AtanDown ^ 2)) = q11EdgeS004G035082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04AtanDown ^ 2) 3 q11EdgeS004G035082P04AtanP3 q11EdgeS004G035082P04AtanP4 q11EdgeS004G035082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ddd57f264d98fb40 : q11EdgeS004G035082P04AtanP5 = N3.frac (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanP5_exact : (q11EdgeS004G035082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P04AtanP5 = N3.frac (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddd57f264d98fb40
  have hBridge2 : q11EdgeS004G035082P04AtanP4 = N3.frac (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39c53e80001d3a54
  have hBridge3 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge10 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288433828546408004506571326162767575419535752491835400108555296242190076879927440859635041 : Int) * (23174562744158439152889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04AtanP4 * (q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P04AtanP4 * (q11EdgeS004G035082P04AtanDown ^ 2)) = q11EdgeS004G035082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04AtanDown ^ 2) 4 q11EdgeS004G035082P04AtanP4 q11EdgeS004G035082P04AtanP5 q11EdgeS004G035082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2dc294d050f451dd : q11EdgeS004G035082P04AtanP6 = N3.frac (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanP6_exact : (q11EdgeS004G035082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P04AtanP6 = N3.frac (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2dc294d050f451dd
  have hBridge2 : q11EdgeS004G035082P04AtanP5 = N3.frac (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddd57f264d98fb40
  have hBridge3 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (152231937333 : Int) * (152231937333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23174562744158439152889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P04AtanDown ^ 2) = (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanDown) := pow_two q11EdgeS004G035082P04AtanDown
  have hBridge10 : (q11EdgeS004G035082P04AtanDown ^ 2) = N3.frac (23174562744158439152889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6684327857186569827720795908928135988599869637054561490942514695640163236406289273131939042493098725849740783449 : Int) * (23174562744158439152889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P04AtanP5 * (q11EdgeS004G035082P04AtanDown ^ 2)) = N3.frac (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P04AtanP5 * (q11EdgeS004G035082P04AtanDown ^ 2)) = q11EdgeS004G035082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P04AtanDown ^ 2) 5 q11EdgeS004G035082P04AtanP5 q11EdgeS004G035082P04AtanP6 q11EdgeS004G035082P04AtanP5_exact hBridge19
def q11EdgeS004G035082P04AtanSeries : QI := ⟨((337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829 : Rat) / (715 * 2 ^ 520)), ((337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G035082P04AtanShifted : QI := ⟨((182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Rat) / (68187713623046875 * 2 ^ 520)), ((182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G035082P04AtanPositive : QI := ⟨((182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Rat) / (68187713623046875 * 2 ^ 520)), ((182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G035082P04AtanValue : QI := ⟨((858807186979 : Rat) / 1099511627776), ((429403593491 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_820b21d0375ee91f : q11EdgeS004G035082P04AtanSeries.lo = N3.frac (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f964513d5b242f5 : q11EdgeS004G035082P04AtanSeries.hi = N3.frac (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanSeries_exact : atser q11EdgeS004G035082P04AtanRatio = q11EdgeS004G035082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P04AtanRatio q11EdgeS004G035082P04AtanDown q11EdgeS004G035082P04AtanUp q11EdgeS004G035082P04AtanH0 q11EdgeS004G035082P04AtanP6 q11EdgeS004G035082P04AtanSeries
    q11EdgeS004G035082P04AtanDown_exact q11EdgeS004G035082P04AtanUp_exact q11EdgeS004G035082P04AtanH0_exact q11EdgeS004G035082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P04AtanDown = N3.frac (152231937333) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P04AtanUp = N3.frac (76115968667) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082P04AtanH0 = N3.frac (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcc445857ffc883f
  have hBridge7 : q11EdgeS004G035082P04AtanP6 = N3.frac (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2dc294d050f451dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (152231937333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152231937333 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (152231937333 : Int) * (141126530040075807782300007346791218220551886365377264166364534319135880626494793006531736371545038856637660375874256409411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (21483965077084562348884448425022160330785782537849048819476992274904421202244324108421145950988721159610714285427827026805428943440863 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanH0) = N3.frac (21483965077084562348884448425022160330785782537849048819476992274904421202244324108421145950988721159610714285427827026805428943440863) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (152231937333 : Int) * (154906375328896293029977839999405326828191578272153000529724251118953319043072316961152167847706510579013864838926845400485894751734161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23581697621550717744595591229168172470975644001244759995628898000110856793117340483417229811269155006240540217097643667978148017596428390427332613 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanP6) = N3.frac (23581697621550717744595591229168172470975644001244759995628898000110856793117340483417229811269155006240540217097643667978148017596428390427332613) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23581697621550717744595591229168172470975644001244759995628898000110856793117340483417229811269155006240540217097643667978148017596428390427332613 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23581697621550717744595591229168172470975644001244759995628898000110856793117340483417229811269155006240540217097643667978148017596428390427332613 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanP6) / (13 : Rat)) = N3.frac (23581697621550717744595591229168172470975644001244759995628898000110856793117340483417229811269155006240540217097643667978148017596428390427332613) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((21483965077084562348884448425022160330785782537849048819476992274904421202244324108421145950988721159610714285427827026805428943440863 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23581697621550717744595591229168172470975644001244759995628898000110856793117340483417229811269155006240540217097643667978148017596428390427332613 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanH0) - ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanP6) / (13 : Rat))) = N3.frac (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((21483965077084562348884448425022160330785782537849048819476992274904421202244324108421145950988721159610714285427827026805428943440863 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23581697621550717744595591229168172470975644001244759995628898000110856793117340483417229811269155006240540217097643667978148017596428390427332613 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (337642761163321810499329619897515047397819261999862896389164090255136910572314798994673141839138825899519659203791558184317413543226459658564476691779442602259 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanH0) + ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanP6) / (13 : Rat))) = N3.frac (337642761163321810499329619897515047397819261999862896389164090255136910572314798994673141839138825899519659203791558184317413543226459658564476691779442602259) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76115968667 : Int) * 1099511627776 - (152231937333 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G035082P04AtanUp - q11EdgeS004G035082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((337642761163321810499329619897515047397819261999862896389164090255136910572314798994673141839138825899519659203791558184317413543226459658564476691779442602259 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanH0) + ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P04AtanUp - q11EdgeS004G035082P04AtanDown)) = N3.frac (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082P04AtanSeries.lo = N3.frac (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_820b21d0375ee91f
  have hBridge52 : q11EdgeS004G035082P04AtanSeries.hi = N3.frac (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f964513d5b242f5
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanH0) - ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanP6) / (13 : Rat))) = q11EdgeS004G035082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanH0) + ((q11EdgeS004G035082P04AtanDown * q11EdgeS004G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P04AtanUp - q11EdgeS004G035082P04AtanDown)) = q11EdgeS004G035082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c37a8fada48f5a9 : q11EdgeS004G035082P04AtanShifted.lo = N3.frac (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef901118b25cef8e : q11EdgeS004G035082P04AtanShifted.hi = N3.frac (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanShifted_exact : atanS q11EdgeS004G035082P04AtanReduced = q11EdgeS004G035082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P04AtanReduced q11EdgeS004G035082P04AtanRatio q11EdgeS004G035082P04AtanIndex q11EdgeS004G035082P04AtanSeries q11EdgeS004G035082P04AtanShifted
    q11EdgeS004G035082P04AtanIndex_exact q11EdgeS004G035082P04AtanRatio_exact q11EdgeS004G035082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P04AtanSeries.lo = N3.frac (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_820b21d0375ee91f
  have hBridge9 : q11EdgeS004G035082P04AtanSeries.hi = N3.frac (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f964513d5b242f5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (337642761160727823760959040945609532362610763028055575549027166655617731792302604747430234385962930620280052153105098760436672739748863376628869568832436014829 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G035082P04AtanSeries.lo) = N3.frac (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (337642761165553860712805554342952889417121375908473144061169544628001207798446939787929274257524844763210055963170834440069219278596704961175167815773440078099 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G035082P04AtanSeries.hi) = N3.frac (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P04AtanShifted.lo = N3.frac (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c37a8fada48f5a9
  have hBridge21 : q11EdgeS004G035082P04AtanShifted.hi = N3.frac (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef901118b25cef8e
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G035082P04AtanSeries.lo) = q11EdgeS004G035082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G035082P04AtanSeries.hi) = q11EdgeS004G035082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a172facc5f5c6dfb : q11EdgeS004G035082P04AtanPositive.lo = N3.frac (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69357355bacdf3db : q11EdgeS004G035082P04AtanPositive.hi = N3.frac (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P04AtanPositive_exact : atanP q11EdgeS004G035082P04AtanMagnitude = q11EdgeS004G035082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P04AtanMagnitude q11EdgeS004G035082P04AtanReduced q11EdgeS004G035082P04AtanShifted q11EdgeS004G035082P04AtanPositive
    q11EdgeS004G035082P04AtanReduced_exact q11EdgeS004G035082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P04AtanMagnitude = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hInt5 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1048363923141676579 : Int) * 1 ≤ (1 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9092096233323421 rfl
  have hBridge8 : q11EdgeS004G035082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P04AtanShifted.lo = N3.frac (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c37a8fada48f5a9
  have hBridge10 : q11EdgeS004G035082P04AtanShifted.hi = N3.frac (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef901118b25cef8e
  have hBridge11 : q11EdgeS004G035082P04AtanPositive.lo = N3.frac (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a172facc5f5c6dfb
  have hBridge12 : q11EdgeS004G035082P04AtanPositive.hi = N3.frac (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69357355bacdf3db
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G035082P04AtanShifted.lo = q11EdgeS004G035082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G035082P04AtanShifted.hi = q11EdgeS004G035082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G035082P04AtanValue_exact : atanI q11EdgeS004G035082P04AtanArgument = q11EdgeS004G035082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P04AtanArgument q11EdgeS004G035082P04AtanMagnitude q11EdgeS004G035082P04AtanPositive q11EdgeS004G035082P04AtanValue
    q11EdgeS004G035082P04AtanMagnitude_exact q11EdgeS004G035082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P04AtanArgument = N3.frac (1048363923141676579) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (1048363923141676579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048363923141676579 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P04AtanPositive.lo = N3.frac (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a172facc5f5c6dfb
  have hBridge10 : q11EdgeS004G035082P04AtanPositive.hi = N3.frac (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69357355bacdf3db
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (858807186979 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163380128742002483604631721080804557753885343183002669074692135026277380019280618297143262341251207803544550239621052061506167279541588475119328152394175278599672857958023168 rfl
  have hInt13 : (182809902671117955505924931331280454197099466088088481619856033727220272568359973916810131705262552553695576943994481805606244426428249581568671833398407161090976034100640093 : Int) * 1099511627776 < ((858807186979 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70667299722571660101311342242368781629604563109076463373363197792596186423653612377010549260050939432743847675499493015652866563489217128193661570246208721400327142041976831 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P04AtanPositive.lo) = N3.frac (858807186979) 1099511627776 := root129_rdn_cert (858807186979 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((858807186982 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 201331924352133028453887224210272722796216924945011691822448674463773691829441389799535313754593208090459197038993149947316928530249413145308650314065046346945160230471729151 rfl
  have hInt17 : (182809902671578202255259331371033419173182901377098450052026539355060763642922319014080894297542613911342883279596498796557489731505830604908379146711977447215491111225624227 : Int) * 1099511627776 ≤ (858807186982 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32715504112441115252055839112900616587272981347067440625606658355099874613492840874618497846708939145829200876127395129842105312781392458004339408575337653054839769528270848 rfl
  have hBridge18 : (rup q11EdgeS004G035082P04AtanPositive.hi) = N3.frac (858807186982) 1099511627776 := root129_rup_cert (858807186982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P04AtanValue.lo = N3.frac (858807186979) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G035082P04AtanValue.hi = N3.frac (429403593491) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858807186979 : Int) * 1099511627776 = (858807186979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P04AtanPositive.lo) = q11EdgeS004G035082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (858807186982 : Int) * 549755813888 = (429403593491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P04AtanPositive.hi) = q11EdgeS004G035082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P04 : EV := ⟨⟨((145672857835 : Rat) / 1099511627776), ((9104553615 : Rat) / 68719476736)⟩, ⟨((379738400041 : Rat) / 1099511627776), ((189869200021 : Rat) / 549755813888)⟩, ⟨((858807186979 : Rat) / 1099511627776), ((429403593491 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G035082P04AtU_exact : edge q11EdgeS004G035082P04U q11EdgeS004G035082Y = q11EdgeS004G035082P04 := by
  refine q11Edge082_exact q11EdgeS004G035082P04U q11EdgeS004G035082Y q11EdgeS004G035082P04LogArgument q11EdgeS004G035082P04AtanArgument q11EdgeS004G035082P04LogValue q11EdgeS004G035082P04AtanValue q11EdgeS004G035082P04
    q11EdgeS004G035082P04LogArgument_exact q11EdgeS004G035082P04AtanArgument_exact q11EdgeS004G035082P04LogValue_exact q11EdgeS004G035082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P04U = N3.frac (1048363923141676579) (1054187765894605000) := rfl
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
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (1048363923141676579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048363923141676579 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P04LogValue.lo = N3.frac (379738400041) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G035082P04LogValue.hi = N3.frac (189869200021) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (379738400041 : Int) * (1099511627776 : Int) = (379738400041 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.lo) = N3.frac (379738400041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (189869200021 : Int) * (549755813888 : Int) = (189869200021 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.hi) = N3.frac (189869200021) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P04AtanValue.lo = N3.frac (858807186979) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G035082P04AtanValue.hi = N3.frac (429403593491) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((379738400041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-719773227735 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.lo) - (1 : Rat)) = N3.frac (-719773227735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (231818341292064392081309696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1048363923141676579 : Int) * (-719773227735 : Int) * (231818341292064392081309696000 : Int) = (-150916856960122402593256543713 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.lo) - (1 : Rat))) = N3.frac (-150916856960122402593256543713) (231818341292064392081309696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (858807186979 : Int) * (28977292661508049010163712 : Int) = (22703770733836366792953125 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.lo) = N3.frac (22703770733836366792953125) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (231818341292064392081309696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (231818341292064392081309696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-150916856960122402593256543713 : Int) * 28977292661508049010163712 + (22703770733836366792953125 : Int) * 231818341292064392081309696000) * (231818341292064392081309696000 : Int) = (30713308910568531750368456287 : Int) * 231818341292064392081309696000 * 28977292661508049010163712 := rfl
  have hBridge57 : ((q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.lo)) = N3.frac (30713308910568531750368456287) (231818341292064392081309696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((189869200021 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-359886613867 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.hi) - (1 : Rat)) = N3.frac (-359886613867) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1048363923141676579 : Int) * (-359886613867 : Int) * (579545853230160980203274240000 : Int) = (-377292142399781824521570520993 : Int) * 1054187765894605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.hi) - (1 : Rat))) = N3.frac (-377292142399781824521570520993) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (429403593491 : Int) * (14488646330754024505081856 : Int) = (11351885366957837997203125 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.hi) = N3.frac (11351885366957837997203125) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-377292142399781824521570520993 : Int) * 14488646330754024505081856 + (11351885366957837997203125 : Int) * 579545853230160980203274240000) * (579545853230160980203274240000 : Int) = (76783272278531695366554479007 : Int) * 579545853230160980203274240000 * 14488646330754024505081856 := rfl
  have hBridge77 : ((q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.hi)) = N3.frac (76783272278531695366554479007) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (231818341292064392081309696000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (145672857835 : Int) * 231818341292064392081309696000 ≤ (30713308910568531750368456287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61925153123632753868602867712 rfl
  have hInt80 : (30713308910568531750368456287 : Int) * 1099511627776 < ((145672857835 : Int)+1) * 231818341292064392081309696000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169893188168431638212706828287 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.lo))) = N3.frac (145672857835) 1099511627776 := root129_rdn_cert (145672857835 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (579545853230160980203274240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((145672857840 : Int)-1) * 579545853230160980203274240000 < (76783272278531695366554479007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157001415452810515719422738431 rfl
  have hInt84 : (76783272278531695366554479007 : Int) * 1099511627776 ≤ (145672857840 : Int) * 579545853230160980203274240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422544437777350464483851501568 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.hi))) = N3.frac (145672857840) 1099511627776 := root129_rup_cert (145672857840 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P04.g.lo = N3.frac (145672857835) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (145672857835 : Int) * 1099511627776 = (145672857835 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.lo))) = q11EdgeS004G035082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P04.g.hi = N3.frac (9104553615) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (145672857840 : Int) * 68719476736 = (9104553615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P04AtanValue.hi))) = q11EdgeS004G035082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P04.l.lo = N3.frac (379738400041) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (379738400041 : Int) * 1099511627776 = (379738400041 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.lo) = q11EdgeS004G035082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P04.l.hi = N3.frac (189869200021) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (189869200021 : Int) * 549755813888 = (189869200021 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P04LogValue.hi) = q11EdgeS004G035082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P04.a.lo = N3.frac (858807186979) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858807186979 : Int) * 1099511627776 = (858807186979 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G035082P04AtanValue.lo = q11EdgeS004G035082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P04.a.hi = N3.frac (429403593491) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429403593491 : Int) * 549755813888 = (429403593491 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G035082P04AtanValue.hi = q11EdgeS004G035082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P04_exact : edge (q11EdgeS004G035082X - pinnedEdge 4) q11EdgeS004G035082Y = q11EdgeS004G035082P04 := by
  rw [q11EdgeS004G035082P04U_exact]
  exact q11EdgeS004G035082P04AtU_exact

end Li2Lean.P0.Q11Data
end
