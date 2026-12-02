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
def q11EdgeS004G035082E0U : Rat := ((1839004747562630329 : Rat) / 1054187765894605000)
def q11EdgeS004G035082E0LogArgument : Rat := ((4500151694470314076381521413110648241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082E0AtanArgument : Rat := ((1839004747562630329 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082E0U_exact : q11EdgeS004G035082X = q11EdgeS004G035082E0U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082E0U = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839004747562630329 : Int) * 1054187765894605000 = (1839004747562630329 : Int) * 1054187765894605000 := rfl
  have hBridge6 : q11EdgeS004G035082X = q11EdgeS004G035082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G035082E0LogArgument_exact : q11EdgeS004G035082E0U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082E0LogArgument := by
  have hBridge1 : q11EdgeS004G035082E0U = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839004747562630329 : Int) * (1839004747562630329 : Int) * (1111311845761858516815968106025000000 : Int) = (3381938461557893700990896413110648241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082E0U * q11EdgeS004G035082E0U) = N3.frac (3381938461557893700990896413110648241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0U ^ 2) = (q11EdgeS004G035082E0U * q11EdgeS004G035082E0U) := pow_two q11EdgeS004G035082E0U
  have hBridge8 : (q11EdgeS004G035082E0U ^ 2) = N3.frac (3381938461557893700990896413110648241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3381938461557893700990896413110648241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (4500151694470314076381521413110648241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082E0U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (4500151694470314076381521413110648241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082E0LogArgument = N3.frac (4500151694470314076381521413110648241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4500151694470314076381521413110648241 : Int) * 1111311845761858516815968106025000000 = (4500151694470314076381521413110648241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082E0U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082E0AtanArgument_exact : q11EdgeS004G035082E0U / q11EdgeS004G035082Y = q11EdgeS004G035082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G035082E0U = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1839004747562630329 : Int) * 210837553178921 * (1057456019375000000 : Int) = (1839004747562630329 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082E0U / q11EdgeS004G035082Y) = N3.frac (1839004747562630329) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082E0AtanArgument = N3.frac (1839004747562630329) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1839004747562630329 : Int) * 1057456019375000000 = (1839004747562630329 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082E0U / q11EdgeS004G035082Y) = q11EdgeS004G035082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082E0LogK : Int := 2
def q11EdgeS004G035082E0LogDown : Rat := ((556545979161 : Rat) / 549755813888)
def q11EdgeS004G035082E0LogUp : Rat := ((1113091958323 : Rat) / 1099511627776)
def q11EdgeS004G035082E0LogY : Rat := ((6790165273 : Rat) / 1106301793049)
theorem q11EdgeS004G035082E0LogK_exact : logRed q11EdgeS004G035082E0LogArgument = q11EdgeS004G035082E0LogK := by
  have hBridge1 : q11EdgeS004G035082E0LogArgument = N3.frac (4500151694470314076381521413110648241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (290938637142631898294806410410585361 : Int) * 4500151694470314076381521413110648241 + (-1178128358765699711509128710104483079 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082E0LogArgument.num = (4500151694470314076381521413110648241 : Int) ∧ q11EdgeS004G035082E0LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (290938637142631898294806410410585361) (-1178128358765699711509128710104483079) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 4500151694470314076381521413110648241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4500151694470314076381521413110648241 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4500151694470314076381521413110648241 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4445247383047434067263872424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4500151694470314076381521413110648241 : Int) * 1 * (4445247383047434067263872424100000000 : Int) = (4500151694470314076381521413110648241 : Int) * 1111311845761858516815968106025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082E0LogArgument / pow2z (2 : Int)) = N3.frac (4500151694470314076381521413110648241) (4445247383047434067263872424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4445247383047434067263872424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4445247383047434067263872424099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4500151694470314076381521413110648241 : Int) * 3 ≤ (4 : Int) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4280534448778794039910925457068055277 rfl
  have hBridge42 : (q11EdgeS004G035082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4445247383047434067263872424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4445247383047434067263872424099999999 rfl
  have hInt45 : (2 : Int) * 4445247383047434067263872424100000000 ≤ (4500151694470314076381521413110648241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4609960317316074094616819391131944723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 119 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G035082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4500151694470314076381521413110648241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G035082E0LogDown_exact : rdn (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK) = q11EdgeS004G035082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G035082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogArgument = N3.frac (4500151694470314076381521413110648241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4445247383047434067263872424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4500151694470314076381521413110648241 : Int) * 1 * (4445247383047434067263872424100000000 : Int) = (4500151694470314076381521413110648241 : Int) * 1111311845761858516815968106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK) = N3.frac (4500151694470314076381521413110648241) (4445247383047434067263872424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4445247383047434067263872424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1113091958322 : Int) * 4445247383047434067263872424100000000 ≤ (4500151694470314076381521413110648241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3965598084291376074046286700261142016 rfl
  have hInt18 : (4500151694470314076381521413110648241 : Int) * 1099511627776 < ((1113091958322 : Int)+1) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479649298756057993217585723838857983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK)) = N3.frac (1113091958322) 1099511627776 := root129_rdn_cert (1113091958322 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082E0LogDown = N3.frac (556545979161) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1113091958322 : Int) * 549755813888 = (556545979161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK)) = q11EdgeS004G035082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082E0LogUp_exact : rup (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK) = q11EdgeS004G035082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G035082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogArgument = N3.frac (4500151694470314076381521413110648241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4445247383047434067263872424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4500151694470314076381521413110648241 : Int) * 1 * (4445247383047434067263872424100000000 : Int) = (4500151694470314076381521413110648241 : Int) * 1111311845761858516815968106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK) = N3.frac (4500151694470314076381521413110648241) (4445247383047434067263872424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4445247383047434067263872424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1113091958323 : Int)-1) * 4445247383047434067263872424100000000 < (4500151694470314076381521413110648241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3965598084291376074046286700261142015 rfl
  have hInt18 : (4500151694470314076381521413110648241 : Int) * 1099511627776 ≤ (1113091958323 : Int) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479649298756057993217585723838857984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK)) = N3.frac (1113091958323) 1099511627776 := root129_rup_cert (1113091958323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082E0LogUp = N3.frac (1113091958323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1113091958323 : Int) * 1099511627776 = (1113091958323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082E0LogArgument / pow2z q11EdgeS004G035082E0LogK)) = q11EdgeS004G035082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082E0LogY_exact : logCoordinate q11EdgeS004G035082E0LogDown = q11EdgeS004G035082E0LogY := by
  have hBridge1 : q11EdgeS004G035082E0LogDown = N3.frac (556545979161) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((556545979161 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (6790165273 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082E0LogDown - (1 : Rat)) = N3.frac (6790165273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((556545979161 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1106301793049 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082E0LogDown + (1 : Rat)) = N3.frac (1106301793049) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6790165273 : Int) * 549755813888 * (1106301793049 : Int) = (6790165273 : Int) * 549755813888 * (1106301793049 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082E0LogDown - (1 : Rat)) / (q11EdgeS004G035082E0LogDown + (1 : Rat))) = N3.frac (6790165273) (1106301793049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082E0LogDown = ((q11EdgeS004G035082E0LogDown - (1 : Rat)) / (q11EdgeS004G035082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082E0LogDown = N3.frac (6790165273) (1106301793049) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt23 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6790165273 : Int) * 1106301793049 = (6790165273 : Int) * 1106301793049 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082E0LogDown = q11EdgeS004G035082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082E0LogH0 : Rat := ((9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548 : Rat) / 9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465)
def q11EdgeS004G035082E0LogH1 : Rat := ((2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227 : Rat) / 7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465)
def q11EdgeS004G035082E0LogH2 : Rat := ((1270534957044061494044803390033663028638643762726490359380634174399280239968 : Rat) / 6352503845462705118705540996152411235610169127677056527990178676574926181465)
def q11EdgeS004G035082E0LogH3 : Rat := ((148300421296351684721573318544938566243739447763215 : Rat) / 1038072532515977406029018962088848533816297926211093)
def q11EdgeS004G035082E0LogH4 : Rat := ((13463355187437668568361172 : Rat) / 121166462073039810046923699)
def q11EdgeS004G035082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082E0LogP1 : Rat := ((46106344434655164529 : Rat) / 1223903657303432424716401)
def q11EdgeS004G035082E0LogP2 : Rat := ((2125794997127057263226456003732059791841 : Rat) / 1497940162360717757617631979926188360485278392801)
def q11EdgeS004G035082E0LogP3 : Rat := ((98012636335006888117203687474235328278927826158715346807889 : Rat) / 1833334443134979832238251369740955623552718362965961479939445505505029201)
def q11EdgeS004G035082E0LogP4 : Rat := ((4519004369810425398014768049687048997100427365587629060736561281876288250169281 : Rat) / 2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601)
def q11EdgeS004G035082E0LogP5 : Rat := ((208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649 : Rat) / 2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001)
def q11EdgeS004G035082E0LogP6 : Rat := ((9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321 : Rat) / 3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401)
theorem q11EdgeS004G035082E0LogH6_exact : hsum (q11EdgeS004G035082E0LogY ^ 2) 6 0 = q11EdgeS004G035082E0LogH6 := by
  have hBridge1 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt2 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge6 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge8 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082E0LogH5_exact : hsum (q11EdgeS004G035082E0LogY ^ 2) 5 1 = q11EdgeS004G035082E0LogH5 := by
  have hBridge1 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt2 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge6 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge8 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46106344434655164529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1223903657303432424716401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH6)) = q11EdgeS004G035082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 5 0 q11EdgeS004G035082E0LogH6 q11EdgeS004G035082E0LogH5 q11EdgeS004G035082E0LogH6_exact hBridge32
theorem q11EdgeS004G035082E0LogH4_exact : hsum (q11EdgeS004G035082E0LogY ^ 2) 4 2 = q11EdgeS004G035082E0LogH4 := by
  have hBridge1 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt2 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge6 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge8 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogH4 = N3.frac (13463355187437668568361172) (121166462073039810046923699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13462940230337756671880411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46106344434655164529 : Int) * (1 : Int) * (13462940230337756671880411 : Int) = (46106344434655164529 : Int) * 1223903657303432424716401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH5) = N3.frac (46106344434655164529) (13462940230337756671880411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13462940230337756671880411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121166462073039810046923699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13462940230337756671880411 + (46106344434655164529 : Int) * 9) * (121166462073039810046923699 : Int) = (13463355187437668568361172 : Int) * 9 * 13462940230337756671880411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH5)) = N3.frac (13463355187437668568361172) (121166462073039810046923699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121166462073039810046923699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121166462073039810046923699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13463355187437668568361172 : Int) * 121166462073039810046923699 = (13463355187437668568361172 : Int) * 121166462073039810046923699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH5)) = q11EdgeS004G035082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 4 1 q11EdgeS004G035082E0LogH5 q11EdgeS004G035082E0LogH4 q11EdgeS004G035082E0LogH5_exact hBridge32
theorem q11EdgeS004G035082E0LogH3_exact : hsum (q11EdgeS004G035082E0LogY ^ 2) 3 3 = q11EdgeS004G035082E0LogH3 := by
  have hBridge1 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt2 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge6 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge8 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogH3 = N3.frac (148300421296351684721573318544938566243739447763215) (1038072532515977406029018962088848533816297926211093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E0LogH4 = N3.frac (13463355187437668568361172) (121166462073039810046923699) := rfl
  have hInt19 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121166462073039810046923699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148296076073711058004145566012692647688042560887299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46106344434655164529 : Int) * (13463355187437668568361172 : Int) * (148296076073711058004145566012692647688042560887299 : Int) = (620746091518102489678933177988365099555267988 : Int) * 1223903657303432424716401 * 121166462073039810046923699 := rfl
  have hBridge23 : ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH4) = N3.frac (620746091518102489678933177988365099555267988) (148296076073711058004145566012692647688042560887299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148296076073711058004145566012692647688042560887299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1038072532515977406029018962088848533816297926211093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148296076073711058004145566012692647688042560887299 + (620746091518102489678933177988365099555267988 : Int) * 7) * (1038072532515977406029018962088848533816297926211093 : Int) = (148300421296351684721573318544938566243739447763215 : Int) * 7 * 148296076073711058004145566012692647688042560887299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH4)) = N3.frac (148300421296351684721573318544938566243739447763215) (1038072532515977406029018962088848533816297926211093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1038072532515977406029018962088848533816297926211093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1038072532515977406029018962088848533816297926211093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148300421296351684721573318544938566243739447763215 : Int) * 1038072532515977406029018962088848533816297926211093 = (148300421296351684721573318544938566243739447763215 : Int) * 1038072532515977406029018962088848533816297926211093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH4)) = q11EdgeS004G035082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 3 2 q11EdgeS004G035082E0LogH4 q11EdgeS004G035082E0LogH3 q11EdgeS004G035082E0LogH4_exact hBridge32
theorem q11EdgeS004G035082E0LogH2_exact : hsum (q11EdgeS004G035082E0LogY ^ 2) 2 4 = q11EdgeS004G035082E0LogH2 := by
  have hBridge1 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt2 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge6 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge8 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogH2 = N3.frac (1270534957044061494044803390033663028638643762726490359380634174399280239968) (6352503845462705118705540996152411235610169127677056527990178676574926181465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E0LogH3 = N3.frac (148300421296351684721573318544938566243739447763215) (1038072532515977406029018962088848533816297926211093) := rfl
  have hInt19 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1038072532515977406029018962088848533816297926211093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1270500769092541023741108199230482247122033825535411305598035735314985236293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46106344434655164529 : Int) * (148300421296351684721573318544938566243739447763215 : Int) * (1270500769092541023741108199230482247122033825535411305598035735314985236293 : Int) = (6837590304094060739038160636156303321987438215810756519687816859000735 : Int) * 1223903657303432424716401 * 1038072532515977406029018962088848533816297926211093 := rfl
  have hBridge23 : ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH3) = N3.frac (6837590304094060739038160636156303321987438215810756519687816859000735) (1270500769092541023741108199230482247122033825535411305598035735314985236293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1270500769092541023741108199230482247122033825535411305598035735314985236293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6352503845462705118705540996152411235610169127677056527990178676574926181465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1270500769092541023741108199230482247122033825535411305598035735314985236293 + (6837590304094060739038160636156303321987438215810756519687816859000735 : Int) * 5) * (6352503845462705118705540996152411235610169127677056527990178676574926181465 : Int) = (1270534957044061494044803390033663028638643762726490359380634174399280239968 : Int) * 5 * 1270500769092541023741108199230482247122033825535411305598035735314985236293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH3)) = N3.frac (1270534957044061494044803390033663028638643762726490359380634174399280239968) (6352503845462705118705540996152411235610169127677056527990178676574926181465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6352503845462705118705540996152411235610169127677056527990178676574926181465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6352503845462705118705540996152411235610169127677056527990178676574926181465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1270534957044061494044803390033663028638643762726490359380634174399280239968 : Int) * 6352503845462705118705540996152411235610169127677056527990178676574926181465 = (1270534957044061494044803390033663028638643762726490359380634174399280239968 : Int) * 6352503845462705118705540996152411235610169127677056527990178676574926181465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH3)) = q11EdgeS004G035082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 2 3 q11EdgeS004G035082E0LogH3 q11EdgeS004G035082E0LogH2 q11EdgeS004G035082E0LogH3_exact hBridge32
theorem q11EdgeS004G035082E0LogH1_exact : hsum (q11EdgeS004G035082E0LogY ^ 2) 1 5 = q11EdgeS004G035082E0LogH1 := by
  have hBridge1 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt2 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge6 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge8 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogH1 = N3.frac (2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227) (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E0LogH2 = N3.frac (1270534957044061494044803390033663028638643762726490359380634174399280239968) (6352503845462705118705540996152411235610169127677056527990178676574926181465) := rfl
  have hInt19 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6352503845462705118705540996152411235610169127677056527990178676574926181465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46106344434655164529 : Int) * (1270534957044061494044803390033663028638643762726490359380634174399280239968 : Int) * (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) = (58579722345743303195416152709695810371033923579196085997589450966331093706246389434469641695072 : Int) * 1223903657303432424716401 * 6352503845462705118705540996152411235610169127677056527990178676574926181465 := rfl
  have hBridge23 : ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH2) = N3.frac (58579722345743303195416152709695810371033923579196085997589450966331093706246389434469641695072) (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 + (58579722345743303195416152709695810371033923579196085997589450966331093706246389434469641695072 : Int) * 3) * (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) = (2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227 : Int) * 3 * 7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH2)) = N3.frac (2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227) (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227 : Int) * 7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 = (2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227 : Int) * 7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH2)) = q11EdgeS004G035082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 1 4 q11EdgeS004G035082E0LogH2 q11EdgeS004G035082E0LogH1 q11EdgeS004G035082E0LogH2_exact hBridge32
theorem q11EdgeS004G035082E0LogH0_exact : hsum (q11EdgeS004G035082E0LogY ^ 2) 0 6 = q11EdgeS004G035082E0LogH0 := by
  have hBridge1 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt2 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge6 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge8 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E0LogH0 = N3.frac (9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548) (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E0LogH1 = N3.frac (2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227) (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465) := rfl
  have hInt19 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46106344434655164529 : Int) * (2591676142887653508884975700990615194833985604457933095641423611802142039672037239871081973804264227 : Int) * (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) = (119492712907056726326174895168657721594885718965678800583108803240769293593626070610583612833198569190094623628474004083 : Int) * 1223903657303432424716401 * 7774852689495923296745340854513716497070843711603061698666278067053527125734992980444942512487707465 := rfl
  have hBridge23 : ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH1) = N3.frac (119492712907056726326174895168657721594885718965678800583108803240769293593626070610583612833198569190094623628474004083) (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 + (119492712907056726326174895168657721594885718965678800583108803240769293593626070610583612833198569190094623628474004083 : Int) * 1) * (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) = (9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548 : Int) * 1 * 9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH1)) = N3.frac (9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548) (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548 : Int) * 9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 = (9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548 : Int) * 9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082E0LogY ^ 2) * q11EdgeS004G035082E0LogH1)) = q11EdgeS004G035082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 0 5 q11EdgeS004G035082E0LogH1 q11EdgeS004G035082E0LogH0 q11EdgeS004G035082E0LogH1_exact hBridge32
theorem q11EdgeS004G035082E0LogP0_exact : (q11EdgeS004G035082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082E0LogP0 := by
  have hBridge1 : q11EdgeS004G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082E0LogP1_exact : (q11EdgeS004G035082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082E0LogP1 := by
  have hBridge1 : q11EdgeS004G035082E0LogP1 = N3.frac (46106344434655164529) (1223903657303432424716401) := rfl
  have hBridge2 : q11EdgeS004G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt4 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge8 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge10 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46106344434655164529 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1 * 1223903657303432424716401 := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogP0 * (q11EdgeS004G035082E0LogY ^ 2)) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46106344434655164529 : Int) * 1223903657303432424716401 = (46106344434655164529 : Int) * 1223903657303432424716401 := rfl
  have hBridge19 : (q11EdgeS004G035082E0LogP0 * (q11EdgeS004G035082E0LogY ^ 2)) = q11EdgeS004G035082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 0 q11EdgeS004G035082E0LogP0 q11EdgeS004G035082E0LogP1 q11EdgeS004G035082E0LogP0_exact hBridge19
theorem q11EdgeS004G035082E0LogP2_exact : (q11EdgeS004G035082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082E0LogP2 := by
  have hBridge1 : q11EdgeS004G035082E0LogP2 = N3.frac (2125794997127057263226456003732059791841) (1497940162360717757617631979926188360485278392801) := rfl
  have hBridge2 : q11EdgeS004G035082E0LogP1 = N3.frac (46106344434655164529) (1223903657303432424716401) := rfl
  have hBridge3 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt4 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge8 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge10 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge9.trans hBridge8
  have hInt11 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1497940162360717757617631979926188360485278392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46106344434655164529 : Int) * (46106344434655164529 : Int) * (1497940162360717757617631979926188360485278392801 : Int) = (2125794997127057263226456003732059791841 : Int) * 1223903657303432424716401 * 1223903657303432424716401 := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogP1 * (q11EdgeS004G035082E0LogY ^ 2)) = N3.frac (2125794997127057263226456003732059791841) (1497940162360717757617631979926188360485278392801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1497940162360717757617631979926188360485278392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1497940162360717757617631979926188360485278392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2125794997127057263226456003732059791841 : Int) * 1497940162360717757617631979926188360485278392801 = (2125794997127057263226456003732059791841 : Int) * 1497940162360717757617631979926188360485278392801 := rfl
  have hBridge19 : (q11EdgeS004G035082E0LogP1 * (q11EdgeS004G035082E0LogY ^ 2)) = q11EdgeS004G035082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 1 q11EdgeS004G035082E0LogP1 q11EdgeS004G035082E0LogP2 q11EdgeS004G035082E0LogP1_exact hBridge19
theorem q11EdgeS004G035082E0LogP3_exact : (q11EdgeS004G035082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082E0LogP3 := by
  have hBridge1 : q11EdgeS004G035082E0LogP3 = N3.frac (98012636335006888117203687474235328278927826158715346807889) (1833334443134979832238251369740955623552718362965961479939445505505029201) := rfl
  have hBridge2 : q11EdgeS004G035082E0LogP2 = N3.frac (2125794997127057263226456003732059791841) (1497940162360717757617631979926188360485278392801) := rfl
  have hBridge3 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt4 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge8 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge10 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge9.trans hBridge8
  have hInt11 : (1497940162360717757617631979926188360485278392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1833334443134979832238251369740955623552718362965961479939445505505029201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2125794997127057263226456003732059791841 : Int) * (46106344434655164529 : Int) * (1833334443134979832238251369740955623552718362965961479939445505505029201 : Int) = (98012636335006888117203687474235328278927826158715346807889 : Int) * 1497940162360717757617631979926188360485278392801 * 1223903657303432424716401 := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogP2 * (q11EdgeS004G035082E0LogY ^ 2)) = N3.frac (98012636335006888117203687474235328278927826158715346807889) (1833334443134979832238251369740955623552718362965961479939445505505029201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1833334443134979832238251369740955623552718362965961479939445505505029201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833334443134979832238251369740955623552718362965961479939445505505029201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98012636335006888117203687474235328278927826158715346807889 : Int) * 1833334443134979832238251369740955623552718362965961479939445505505029201 = (98012636335006888117203687474235328278927826158715346807889 : Int) * 1833334443134979832238251369740955623552718362965961479939445505505029201 := rfl
  have hBridge19 : (q11EdgeS004G035082E0LogP2 * (q11EdgeS004G035082E0LogY ^ 2)) = q11EdgeS004G035082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 2 q11EdgeS004G035082E0LogP2 q11EdgeS004G035082E0LogP3 q11EdgeS004G035082E0LogP2_exact hBridge19
theorem q11EdgeS004G035082E0LogP4_exact : (q11EdgeS004G035082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082E0LogP4 := by
  have hBridge1 : q11EdgeS004G035082E0LogP4 = N3.frac (4519004369810425398014768049687048997100427365587629060736561281876288250169281) (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601) := rfl
  have hBridge2 : q11EdgeS004G035082E0LogP3 = N3.frac (98012636335006888117203687474235328278927826158715346807889) (1833334443134979832238251369740955623552718362965961479939445505505029201) := rfl
  have hBridge3 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt4 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge8 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge10 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge9.trans hBridge8
  have hInt11 : (1833334443134979832238251369740955623552718362965961479939445505505029201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98012636335006888117203687474235328278927826158715346807889 : Int) * (46106344434655164529 : Int) * (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 : Int) = (4519004369810425398014768049687048997100427365587629060736561281876288250169281 : Int) * 1833334443134979832238251369740955623552718362965961479939445505505029201 * 1223903657303432424716401 := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogP3 * (q11EdgeS004G035082E0LogY ^ 2)) = N3.frac (4519004369810425398014768049687048997100427365587629060736561281876288250169281) (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4519004369810425398014768049687048997100427365587629060736561281876288250169281 : Int) * 2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 = (4519004369810425398014768049687048997100427365587629060736561281876288250169281 : Int) * 2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 := rfl
  have hBridge19 : (q11EdgeS004G035082E0LogP3 * (q11EdgeS004G035082E0LogY ^ 2)) = q11EdgeS004G035082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 3 q11EdgeS004G035082E0LogP3 q11EdgeS004G035082E0LogP4 q11EdgeS004G035082E0LogP3_exact hBridge19
theorem q11EdgeS004G035082E0LogP5_exact : (q11EdgeS004G035082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082E0LogP5 := by
  have hBridge1 : q11EdgeS004G035082E0LogP5 = N3.frac (208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649) (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001) := rfl
  have hBridge2 : q11EdgeS004G035082E0LogP4 = N3.frac (4519004369810425398014768049687048997100427365587629060736561281876288250169281) (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601) := rfl
  have hBridge3 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt4 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge8 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge10 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge9.trans hBridge8
  have hInt11 : (2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4519004369810425398014768049687048997100427365587629060736561281876288250169281 : Int) * (46106344434655164529 : Int) * (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 : Int) = (208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649 : Int) * 2243824730013253476694182064794723375778021273189916796151884002035649964137083111239521648625601 * 1223903657303432424716401 := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogP4 * (q11EdgeS004G035082E0LogY ^ 2)) = N3.frac (208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649) (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649 : Int) * 2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 = (208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649 : Int) * 2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 := rfl
  have hBridge19 : (q11EdgeS004G035082E0LogP4 * (q11EdgeS004G035082E0LogY ^ 2)) = q11EdgeS004G035082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 4 q11EdgeS004G035082E0LogP4 q11EdgeS004G035082E0LogP5 q11EdgeS004G035082E0LogP4_exact hBridge19
theorem q11EdgeS004G035082E0LogP6_exact : (q11EdgeS004G035082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082E0LogP6 := by
  have hBridge1 : q11EdgeS004G035082E0LogP6 = N3.frac (9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321) (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401) := rfl
  have hBridge2 : q11EdgeS004G035082E0LogP5 = N3.frac (208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649) (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001) := rfl
  have hBridge3 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hInt4 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge8 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge10 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge9.trans hBridge8
  have hInt11 : (2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208354771976191276054426224692669490013664035459967688144421730000740889405092143219822345156633649 : Int) * (46106344434655164529 : Int) * (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 : Int) = (9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321 : Int) * 2746225293411107767060519034692040868493282158203727724314347241480437053063798923134958215374182264140903928483853182001 * 1223903657303432424716401 := rfl
  have hBridge15 : (q11EdgeS004G035082E0LogP5 * (q11EdgeS004G035082E0LogY ^ 2)) = N3.frac (9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321) (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321 : Int) * 3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 = (9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321 : Int) * 3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 := rfl
  have hBridge19 : (q11EdgeS004G035082E0LogP5 * (q11EdgeS004G035082E0LogY ^ 2)) = q11EdgeS004G035082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0LogY ^ 2) 5 q11EdgeS004G035082E0LogP5 q11EdgeS004G035082E0LogP6 q11EdgeS004G035082E0LogP5_exact hBridge19
def q11EdgeS004G035082E0LogPositive : QI := ⟨((384435979351 : Rat) / 274877906944), ((768871958703 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082E0LogPositive_exact : logPos q11EdgeS004G035082E0LogArgument q11EdgeS004G035082E0LogK = q11EdgeS004G035082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082E0LogArgument q11EdgeS004G035082E0LogK q11EdgeS004G035082E0LogDown q11EdgeS004G035082E0LogUp q11EdgeS004G035082E0LogY q11EdgeS004G035082E0LogH0 q11EdgeS004G035082E0LogP6 q11EdgeS004G035082E0LogPositive
    q11EdgeS004G035082E0LogDown_exact q11EdgeS004G035082E0LogUp_exact q11EdgeS004G035082E0LogY_exact q11EdgeS004G035082E0LogH0_exact q11EdgeS004G035082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E0LogDown = N3.frac (556545979161) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G035082E0LogUp = N3.frac (1113091958323) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082E0LogY = N3.frac (6790165273) (1106301793049) := rfl
  have hBridge7 : q11EdgeS004G035082E0LogH0 = N3.frac (9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548) (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465) := rfl
  have hBridge8 : q11EdgeS004G035082E0LogP6 = N3.frac (9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321) (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (556545979161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556545979160 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1106301793049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106301793048 rfl
  have hInt15 : (0 : Int) * 1106301793049 ≤ (6790165273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6790165273 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G035082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6790165273 : Int) * (9515790134382395469591024630103090267050817563894882243549796300532955158159656894733240799884374743817422206820179749637548 : Int) * (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 : Int) = (64613787715639345020169502955813673941312757548617488032576155086102743507001924836212668278121623800787331721129408291606712766470604 : Int) * 1106301793049 * 9515670641669488412864698455207921609329222678175916564749213191729714388866063268662630216271541545248232112196551275633465 := rfl
  have hBridge21 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0) = N3.frac (64613787715639345020169502955813673941312757548617488032576155086102743507001924836212668278121623800787331721129408291606712766470604) (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (64613787715639345020169502955813673941312757548617488032576155086102743507001924836212668278121623800787331721129408291606712766470604 : Int) * (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 : Int) = (129227575431278690040339005911627347882625515097234976065152310172205487014003849672425336556243247601574663442258816583213425532941208 : Int) * 1 * 10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) = N3.frac (129227575431278690040339005911627347882625515097234976065152310172205487014003849672425336556243247601574663442258816583213425532941208) (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3718407750704190127944287864200937958296354193133957006415024562960514123198678547470127225704802342762790232881867565827149291173900215532018104533805214649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6790165273 : Int) * (9606476881338312477278035802512602437359138361453132249453775647926669468811980283258515106295598150976480981872636321 : Int) * (3718407750704190127944287864200937958296354193133957006415024562960514123198678547470127225704802342762790232881867565827149291173900215532018104533805214649 : Int) = (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633 : Int) * 1106301793049 * 3361115180385046600123715591587110348567053064564789516029781827059783870089731598071928983486043959229101673235416679685896408801437503862698401 := rfl
  have hBridge31 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) = N3.frac (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633) (3718407750704190127944287864200937958296354193133957006415024562960514123198678547470127225704802342762790232881867565827149291173900215532018104533805214649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1106301793049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6790165273 : Int) * (6790165273 : Int) * (1223903657303432424716401 : Int) = (46106344434655164529 : Int) * 1106301793049 * 1106301793049 := rfl
  have hBridge36 : (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) = N3.frac (46106344434655164529) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G035082E0LogY ^ 2) = (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogY) := pow_two q11EdgeS004G035082E0LogY
  have hBridge38 : (q11EdgeS004G035082E0LogY ^ 2) = N3.frac (46106344434655164529) (1223903657303432424716401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1223903657303432424716401 - (46106344434655164529 : Int) * 1) * (1223903657303432424716401 : Int) = (1223857550958997769551872 : Int) * 1 * 1223903657303432424716401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2)) = N3.frac (1223857550958997769551872) (1223903657303432424716401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3718407750704190127944287864200937958296354193133957006415024562960514123198678547470127225704802342762790232881867565827149291173900215532018104533805214649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1223903657303432424716401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3718267672530978202893882443688614772643875318072166607141168360037760121964433321043179375093039718987036756784392508095388327503858490596457063242665033728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1223857550958997769551872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633 : Int) * 1223903657303432424716401 * (3718267672530978202893882443688614772643875318072166607141168360037760121964433321043179375093039718987036756784392508095388327503858490596457063242665033728 : Int) = (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633 : Int) * 3718407750704190127944287864200937958296354193133957006415024562960514123198678547470127225704802342762790232881867565827149291173900215532018104533805214649 * (1223857550958997769551872 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))) = N3.frac (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633) (3718267672530978202893882443688614772643875318072166607141168360037760121964433321043179375093039718987036756784392508095388327503858490596457063242665033728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3718267672530978202893882443688614772643875318072166607141168360037760121964433321043179375093039718987036756784392508095388327503858490596457063242665033728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633 : Int) * (1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 : Int) = (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633 : Int) * 1 * 3718267672530978202893882443688614772643875318072166607141168360037760121964433321043179375093039718987036756784392508095388327503858490596457063242665033728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2)))) = N3.frac (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633) (1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G035082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G035082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G035082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G035082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1113091958323 : Int) * 549755813888 - (556545979161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G035082E0LogUp - q11EdgeS004G035082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1113091958322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (556545979161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1113091958322 : Int) = (1 : Int) * 1099511627776 * (556545979161 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G035082E0LogUp - q11EdgeS004G035082E0LogDown) / q11EdgeS004G035082E0LogDown) = N3.frac (1) (1113091958322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((129227575431278690040339005911627347882625515097234976065152310172205487014003849672425336556243247601574663442258816583213425532941208 : Int) * 1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 - (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633 : Int) * 10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785) * (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) = (8786452443538549309065069642596507332600041703919968481596617984842152159226443912999818819941423508685598528084027643477850651161281506304119261172133641927 : Int) * 10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 * 1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) = N3.frac (8786452443538549309065069642596507332600041703919968481596617984842152159226443912999818819941423508685598528084027643477850651161281506304119261172133641927) (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G035082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8786452443538549309065069642596507332600041703919968481596617984842152159226443912999818819941423508685598528084027643477850651161281506304119261172133641927 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640) * (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 : Int) = (95467524781191158739159166151873956325030730170116814378682154784960414870025273738127061313784631694705381067674554238820658215603470546780018591526998266899476931763363351 : Int) * 715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) + ((q11EdgeS004G035082E0LogK : Rat) * L2.lo)) = N3.frac (95467524781191158739159166151873956325030730170116814378682154784960414870025273738127061313784631694705381067674554238820658215603470546780018591526998266899476931763363351) (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((129227575431278690040339005911627347882625515097234976065152310172205487014003849672425336556243247601574663442258816583213425532941208 : Int) * 1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 + (65229565715540751147635920271871759215011179131141180417317400623284745477676465085742672556314274237523512202856517655812680633 : Int) * 10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785) * (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) = (8786452443538549309065069692823272933566420087599627090937872580400760090205152834334217299870677526496476644105885511839841814054385902503637856147897729337 : Int) * 10527203492942683405986745099631224088509552735019410376231075061022547246175181036027345620521653066979415351520385218147370552808784785 * 1859133836265489101446941221844307386321937659036083303570584180018880060982216660521589687546519859493518378392196254047694163751929245298228531621332516864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) = N3.frac (8786452443538549309065069692823272933566420087599627090937872580400760090205152834334217299870677526496476644105885511839841814054385902503637856147897729337) (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1113091958322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8786452443538549309065069692823272933566420087599627090937872580400760090205152834334217299870677526496476644105885511839841814054385902503637856147897729337 : Int) * 1113091958322 + (1 : Int) * 715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640) * (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) = (8786452444181592789534769846155823487342837781759213770127145063829958641330671692871991716035894908922493730435267718986229702257262805368806518804998406457 : Int) * 715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 * 1113091958322 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) + ((q11EdgeS004G035082E0LogUp - q11EdgeS004G035082E0LogDown) / q11EdgeS004G035082E0LogDown)) = N3.frac (8786452444181592789534769846155823487342837781759213770127145063829958641330671692871991716035894908922493730435267718986229702257262805368806518804998406457) (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G035082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8786452444181592789534769846155823487342837781759213770127145063829958641330671692871991716035894908922493730435267718986229702257262805368806518804998406457 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640) * (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 : Int) = (95467524781252484144461331493964919952164761543966622306385861438216410680138568110541336534946548258582345566362494871385049180345937703636690093041609538129186172614615529 : Int) * 715766526962213304057072370410058343733945998728892071874674909307268823478153414300812029705410145905004575680995557808362253044492759439817984674213018992640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) + ((q11EdgeS004G035082E0LogUp - q11EdgeS004G035082E0LogDown) / q11EdgeS004G035082E0LogDown)) + ((q11EdgeS004G035082E0LogK : Rat) * L2.hi)) = N3.frac (95467524781252484144461331493964919952164761543966622306385861438216410680138568110541336534946548258582345566362494871385049180345937703636690093041609538129186172614615529) (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1537743917404 : Int) * 68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 ≤ (95467524781191158739159166151873956325030730170116814378682154784960414870025273738127061313784631694705381067674554238820658215603470546780018591526998266899476931763363351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66178282192404334458925030582046242632346423948628699664253744210511367655349219130358869489377146738337094785053136409402498218434023613083901709659325806097716098552037376 rfl
  have hInt114 : (95467524781191158739159166151873956325030730170116814378682154784960414870025273738127061313784631694705381067674554238820658215603470546780018591526998266899476931763363351 : Int) * 1099511627776 < ((1537743917404 : Int)+1) * 68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2082533138312113758187736676603425463618579897434158142397839394994463441123846656080266033981212207986736361282041756830779392773247909420712612451138193902283901447962623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) + ((q11EdgeS004G035082E0LogK : Rat) * L2.lo))) = N3.frac (1537743917404) 1099511627776 := root129_rdn_cert (1537743917404 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1537743917406 : Int)-1) * 68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 < (95467524781252484144461331493964919952164761543966622306385861438216410680138568110541336534946548258582345566362494871385049180345937703636690093041609538129186172614615529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65345463069494642661739568453944532123037334437017670007903324214509634949956252782921017174276705134154684810842581021226308876924354246219575665203106425647234219197333503 rfl
  have hInt118 : (95467524781252484144461331493964919952164761543966622306385861438216410680138568110541336534946548258582345566362494871385049180345937703636690093041609538129186172614615529 : Int) * 1099511627776 ≤ (1537743917406 : Int) * 68260815330716448217112767258649668095965003846062857806651583605505831096473065786439135523358358946323831146335178166233277611207271522504614322110464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2915352261221805555373198804705135972927669409045187798748259390996196146516813003518118349081653812169146335492597145006968734282917276285038656907357574352765780802666496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) + ((q11EdgeS004G035082E0LogUp - q11EdgeS004G035082E0LogDown) / q11EdgeS004G035082E0LogDown)) + ((q11EdgeS004G035082E0LogK : Rat) * L2.hi))) = N3.frac (1537743917406) 1099511627776 := root129_rup_cert (1537743917406 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G035082E0LogPositive.lo = N3.frac (384435979351) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G035082E0LogPositive.hi = N3.frac (768871958703) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1537743917404 : Int) * 274877906944 = (384435979351 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) + ((q11EdgeS004G035082E0LogK : Rat) * L2.lo))) = q11EdgeS004G035082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1537743917406 : Int) * 549755813888 = (768871958703 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E0LogY * q11EdgeS004G035082E0LogP6) / ((1 : Rat) - (q11EdgeS004G035082E0LogY ^ 2))))) + ((q11EdgeS004G035082E0LogUp - q11EdgeS004G035082E0LogDown) / q11EdgeS004G035082E0LogDown)) + ((q11EdgeS004G035082E0LogK : Rat) * L2.hi))) = q11EdgeS004G035082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G035082E0LogValue : QI := ⟨((384435979351 : Rat) / 274877906944), ((768871958703 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082E0LogValue_exact : logI q11EdgeS004G035082E0LogArgument = q11EdgeS004G035082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082E0LogArgument q11EdgeS004G035082E0LogK q11EdgeS004G035082E0LogPositive q11EdgeS004G035082E0LogValue q11EdgeS004G035082E0LogK_exact q11EdgeS004G035082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E0LogArgument = N3.frac (4500151694470314076381521413110648241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (4500151694470314076381521413110648241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4500151694470314076381521413110648240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082E0LogPositive.lo = N3.frac (384435979351) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G035082E0LogPositive.hi = N3.frac (768871958703) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G035082E0LogValue.lo = N3.frac (384435979351) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G035082E0LogValue.hi = N3.frac (768871958703) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384435979351 : Int) * 274877906944 = (384435979351 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G035082E0LogPositive.lo = q11EdgeS004G035082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (768871958703 : Int) * 549755813888 = (768871958703 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G035082E0LogPositive.hi = q11EdgeS004G035082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082E0AtanMagnitude : Rat := ((1839004747562630329 : Rat) / 1057456019375000000)
def q11EdgeS004G035082E0AtanReduced : Rat := ((1057456019375000000 : Rat) / 1839004747562630329)
def q11EdgeS004G035082E0AtanRatio : Rat := ((275907291187369671 : Rat) / 4735465514500260658)
def q11EdgeS004G035082E0AtanDown : Rat := ((64061975305 : Rat) / 1099511627776)
def q11EdgeS004G035082E0AtanUp : Rat := ((32030987653 : Rat) / 549755813888)
def q11EdgeS004G035082E0AtanIndex : Nat := 2
theorem q11EdgeS004G035082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082E0AtanArgument = q11EdgeS004G035082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082E0AtanArgument = N3.frac (1839004747562630329) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (1839004747562630329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839004747562630329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082E0AtanMagnitude = N3.frac (1839004747562630329) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1839004747562630329 : Int) * 1057456019375000000 = (1839004747562630329 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082E0AtanArgument = q11EdgeS004G035082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082E0AtanMagnitude = q11EdgeS004G035082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G035082E0AtanMagnitude = N3.frac (1839004747562630329) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (1 : Int) * 1057456019375000000 < (1839004747562630329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781548728187630328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1057456019375000000 * (1839004747562630329 : Int) = (1057456019375000000 : Int) * 1 * (1839004747562630329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082E0AtanMagnitude) = N3.frac (1057456019375000000) (1839004747562630329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082E0AtanReduced = N3.frac (1057456019375000000) (1839004747562630329) := rfl
  have hInt14 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057456019375000000 : Int) * 1839004747562630329 = (1057456019375000000 : Int) * 1839004747562630329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082E0AtanMagnitude) = q11EdgeS004G035082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082E0AtanIndex_exact : atIdx q11EdgeS004G035082E0AtanReduced = q11EdgeS004G035082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G035082E0AtanReduced = N3.frac (1057456019375000000) (1839004747562630329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1839004747562630329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839004747562630328 rfl
  have hInt12 : (1 : Int) * 1839004747562630329 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6620643407437369671 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1839004747562630329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839004747562630328 rfl
  have hInt24 : (3 : Int) * 1839004747562630329 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2942633912312109013 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1839004747562630329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839004747562630328 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1057456019375000000 : Int) * 8 < (5 : Int) * 1839004747562630329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735375582813151644 rfl
  have hBridge37 : q11EdgeS004G035082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G035082E0AtanIndex]
theorem q11EdgeS004G035082E0AtanRatio_exact : (q11EdgeS004G035082E0AtanReduced - (q11EdgeS004G035082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082E0AtanReduced * ((q11EdgeS004G035082E0AtanIndex : Rat) / 4)) = q11EdgeS004G035082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G035082E0AtanReduced = N3.frac (1057456019375000000) (1839004747562630329) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G035082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G035082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3678009495125260658 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1057456019375000000 : Int) * 2 - (1 : Int) * 1839004747562630329) * (3678009495125260658 : Int) = (275907291187369671 : Int) * 1839004747562630329 * 2 := rfl
  have hBridge16 : (q11EdgeS004G035082E0AtanReduced - ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (275907291187369671) (3678009495125260658) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057456019375000000 : Int) * (1 : Int) * (1839004747562630329 : Int) = (528728009687500000 : Int) * 1839004747562630329 * 2 := rfl
  have hBridge22 : (q11EdgeS004G035082E0AtanReduced * ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (528728009687500000) (1839004747562630329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1839004747562630329 + (528728009687500000 : Int) * 1) * (1839004747562630329 : Int) = (2367732757250130329 : Int) * 1 * 1839004747562630329 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082E0AtanReduced * ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2367732757250130329) (1839004747562630329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3678009495125260658 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1839004747562630329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4735465514500260658 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2367732757250130329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (275907291187369671 : Int) * 1839004747562630329 * (4735465514500260658 : Int) = (275907291187369671 : Int) * 3678009495125260658 * (2367732757250130329 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082E0AtanReduced - ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082E0AtanReduced * ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (275907291187369671) (4735465514500260658) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082E0AtanRatio = N3.frac (275907291187369671) (4735465514500260658) := rfl
  have hInt35 : (4735465514500260658 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4735465514500260658 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (275907291187369671 : Int) * 4735465514500260658 = (275907291187369671 : Int) * 4735465514500260658 := rfl
  have hBridge38 : ((q11EdgeS004G035082E0AtanReduced - ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082E0AtanReduced * ((q11EdgeS004G035082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082E0AtanDown_exact : rdn q11EdgeS004G035082E0AtanRatio = q11EdgeS004G035082E0AtanDown := by
  have hBridge1 : q11EdgeS004G035082E0AtanRatio = N3.frac (275907291187369671) (4735465514500260658) := rfl
  have hInt2 : 0 < (4735465514500260658 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64061975305 : Int) * 4735465514500260658 ≤ (275907291187369671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1096829084204531006 rfl
  have hInt4 : (275907291187369671 : Int) * 1099511627776 < ((64061975305 : Int)+1) * 4735465514500260658 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3638636430295729651 rfl
  have hBridge5 : (rdn q11EdgeS004G035082E0AtanRatio) = N3.frac (64061975305) 1099511627776 := root129_rdn_cert (64061975305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64061975305 : Int) * 1099511627776 = (64061975305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082E0AtanRatio) = q11EdgeS004G035082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082E0AtanUp_exact : rup q11EdgeS004G035082E0AtanRatio = q11EdgeS004G035082E0AtanUp := by
  have hBridge1 : q11EdgeS004G035082E0AtanRatio = N3.frac (275907291187369671) (4735465514500260658) := rfl
  have hInt2 : 0 < (4735465514500260658 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64061975306 : Int)-1) * 4735465514500260658 < (275907291187369671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096829084204531005 rfl
  have hInt4 : (275907291187369671 : Int) * 1099511627776 ≤ (64061975306 : Int) * 4735465514500260658 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3638636430295729652 rfl
  have hBridge5 : (rup q11EdgeS004G035082E0AtanRatio) = N3.frac (64061975306) 1099511627776 := root129_rup_cert (64061975306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082E0AtanUp = N3.frac (32030987653) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64061975306 : Int) * 549755813888 = (32030987653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082E0AtanRatio) = q11EdgeS004G035082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082E0AtanH0 : Rat := ((1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G035082E0AtanH1 : Rat := ((492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G035082E0AtanH2 : Rat := ((1221463867599378532911913118589757729151980947183262425872425835412191819893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G035082E0AtanH3 : Rat := ((144307698824308916378980596574201340589802506519199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G035082E0AtanH4 : Rat := ((13261248585641115053180711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082E0AtanP1 : Rat := ((4103936679978429843025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082E0AtanP2 : Rat := ((16842296273272377283194344585671926141150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082E0AtanP3 : Rat := ((69119717450946521788866075638768494094773722559709775011630640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082E0AtanP4 : Rat := ((283662943756684608332262140084280353885124816499627806102060374015392819630998937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082E0AtanP5 : Rat := ((1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082E0AtanP6 : Rat := ((4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082E0AtanH6_exact : hsum (-q11EdgeS004G035082E0AtanDown ^ 2) 6 0 = q11EdgeS004G035082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge8 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (-4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082E0AtanH5_exact : hsum (-q11EdgeS004G035082E0AtanDown ^ 2) 5 1 = q11EdgeS004G035082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge8 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (-4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4103936679978429843025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH6)) = q11EdgeS004G035082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E0AtanDown ^ 2) 5 0 q11EdgeS004G035082E0AtanH6 q11EdgeS004G035082E0AtanH5 q11EdgeS004G035082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63fe825f0c867b56 : q11EdgeS004G035082E0AtanH4 = N3.frac (13261248585641115053180711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanH4_exact : hsum (-q11EdgeS004G035082E0AtanDown ^ 2) 4 2 = q11EdgeS004G035082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge8 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (-4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E0AtanH4 = N3.frac (13261248585641115053180711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63fe825f0c867b56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4103936679978429843025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4103936679978429843025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH5) = N3.frac (-4103936679978429843025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4103936679978429843025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261248585641115053180711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH5)) = N3.frac (13261248585641115053180711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261248585641115053180711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261248585641115053180711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH5)) = q11EdgeS004G035082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E0AtanDown ^ 2) 4 1 q11EdgeS004G035082E0AtanH5 q11EdgeS004G035082E0AtanH4 q11EdgeS004G035082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07b57fe9347bf9a0 : q11EdgeS004G035082E0AtanH3 = N3.frac (144307698824308916378980596574201340589802506519199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanH3_exact : hsum (-q11EdgeS004G035082E0AtanDown ^ 2) 3 3 = q11EdgeS004G035082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge8 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (-4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E0AtanH3 = N3.frac (144307698824308916378980596574201340589802506519199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07b57fe9347bf9a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E0AtanH4 = N3.frac (13261248585641115053180711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63fe825f0c867b56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4103936679978429843025 : Int) * (13261248585641115053180711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-54423324492924646169171694958668336590687890775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH4) = N3.frac (-54423324492924646169171694958668336590687890775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-54423324492924646169171694958668336590687890775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144307698824308916378980596574201340589802506519199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH4)) = N3.frac (144307698824308916378980596574201340589802506519199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144307698824308916378980596574201340589802506519199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144307698824308916378980596574201340589802506519199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH4)) = q11EdgeS004G035082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E0AtanDown ^ 2) 3 2 q11EdgeS004G035082E0AtanH4 q11EdgeS004G035082E0AtanH3 q11EdgeS004G035082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47be8e92bc9059e1 : q11EdgeS004G035082E0AtanH2 = N3.frac (1221463867599378532911913118589757729151980947183262425872425835412191819893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanH2_exact : hsum (-q11EdgeS004G035082E0AtanDown ^ 2) 2 4 = q11EdgeS004G035082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge8 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (-4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E0AtanH2 = N3.frac (1221463867599378532911913118589757729151980947183262425872425835412191819893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47be8e92bc9059e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E0AtanH3 = N3.frac (144307698824308916378980596574201340589802506519199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07b57fe9347bf9a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4103936679978429843025 : Int) * (144307698824308916378980596574201340589802506519199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-592229658408361497862409885016960463293078670308302421169452416718736975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH3) = N3.frac (-592229658408361497862409885016960463293078670308302421169452416718736975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-592229658408361497862409885016960463293078670308302421169452416718736975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221463867599378532911913118589757729151980947183262425872425835412191819893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH3)) = N3.frac (1221463867599378532911913118589757729151980947183262425872425835412191819893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221463867599378532911913118589757729151980947183262425872425835412191819893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221463867599378532911913118589757729151980947183262425872425835412191819893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH3)) = q11EdgeS004G035082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E0AtanDown ^ 2) 2 3 q11EdgeS004G035082E0AtanH3 q11EdgeS004G035082E0AtanH2 q11EdgeS004G035082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_538113f86db00d48 : q11EdgeS004G035082E0AtanH1 = N3.frac (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanH1_exact : hsum (-q11EdgeS004G035082E0AtanDown ^ 2) 1 5 = q11EdgeS004G035082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge8 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (-4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E0AtanH1 = N3.frac (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_538113f86db00d48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E0AtanH2 = N3.frac (1221463867599378532911913118589757729151980947183262425872425835412191819893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47be8e92bc9059e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4103936679978429843025 : Int) * (1221463867599378532911913118589757729151980947183262425872425835412191819893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1002562073901881187811675648997268289432955407792301117788135446381809880452189976771219412459265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH2) = N3.frac (-1002562073901881187811675648997268289432955407792301117788135446381809880452189976771219412459265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1002562073901881187811675648997268289432955407792301117788135446381809880452189976771219412459265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH2)) = N3.frac (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH2)) = q11EdgeS004G035082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E0AtanDown ^ 2) 1 4 q11EdgeS004G035082E0AtanH2 q11EdgeS004G035082E0AtanH1 q11EdgeS004G035082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0867b808ef1617d9 : q11EdgeS004G035082E0AtanH0 = N3.frac (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanH0_exact : hsum (-q11EdgeS004G035082E0AtanDown ^ 2) 0 6 = q11EdgeS004G035082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge8 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (-4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E0AtanH0 = N3.frac (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0867b808ef1617d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E0AtanH1 = N3.frac (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_538113f86db00d48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4103936679978429843025 : Int) * (492410443223828347845438338476169270183791789256594488739978475960550946774875777078533022669889791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2020821279550705236190226065427125365797479311958432478230863788228962057793550056166675971828523180640723123602180057775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH1) = N3.frac (-2020821279550705236190226065427125365797479311958432478230863788228962057793550056166675971828523180640723123602180057775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2020821279550705236190226065427125365797479311958432478230863788228962057793550056166675971828523180640723123602180057775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH1)) = N3.frac (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082E0AtanDown ^ 2)) * q11EdgeS004G035082E0AtanH1)) = q11EdgeS004G035082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E0AtanDown ^ 2) 0 5 q11EdgeS004G035082E0AtanH1 q11EdgeS004G035082E0AtanH0 q11EdgeS004G035082E0AtanH1_exact hBridge33
theorem q11EdgeS004G035082E0AtanP0_exact : (q11EdgeS004G035082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03fc9a1bacbe9f4d : q11EdgeS004G035082E0AtanP1 = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanP1_exact : (q11EdgeS004G035082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G035082E0AtanP1 = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03fc9a1bacbe9f4d
  have hBridge2 : q11EdgeS004G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge10 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4103936679978429843025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0AtanP0 * (q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4103936679978429843025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4103936679978429843025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E0AtanP0 * (q11EdgeS004G035082E0AtanDown ^ 2)) = q11EdgeS004G035082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0AtanDown ^ 2) 0 q11EdgeS004G035082E0AtanP0 q11EdgeS004G035082E0AtanP1 q11EdgeS004G035082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_420cf277d303ff3e : q11EdgeS004G035082E0AtanP2 = N3.frac (16842296273272377283194344585671926141150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanP2_exact : (q11EdgeS004G035082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G035082E0AtanP2 = N3.frac (16842296273272377283194344585671926141150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_420cf277d303ff3e
  have hBridge2 : q11EdgeS004G035082E0AtanP1 = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03fc9a1bacbe9f4d
  have hBridge3 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge10 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4103936679978429843025 : Int) * (4103936679978429843025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16842296273272377283194344585671926141150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0AtanP1 * (q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (16842296273272377283194344585671926141150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16842296273272377283194344585671926141150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16842296273272377283194344585671926141150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E0AtanP1 * (q11EdgeS004G035082E0AtanDown ^ 2)) = q11EdgeS004G035082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0AtanDown ^ 2) 1 q11EdgeS004G035082E0AtanP1 q11EdgeS004G035082E0AtanP2 q11EdgeS004G035082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f84e35a54b55d6e : q11EdgeS004G035082E0AtanP3 = N3.frac (69119717450946521788866075638768494094773722559709775011630640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanP3_exact : (q11EdgeS004G035082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G035082E0AtanP3 = N3.frac (69119717450946521788866075638768494094773722559709775011630640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f84e35a54b55d6e
  have hBridge2 : q11EdgeS004G035082E0AtanP2 = N3.frac (16842296273272377283194344585671926141150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_420cf277d303ff3e
  have hBridge3 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge10 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16842296273272377283194344585671926141150625 : Int) * (4103936679978429843025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (69119717450946521788866075638768494094773722559709775011630640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0AtanP2 * (q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (69119717450946521788866075638768494094773722559709775011630640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69119717450946521788866075638768494094773722559709775011630640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (69119717450946521788866075638768494094773722559709775011630640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E0AtanP2 * (q11EdgeS004G035082E0AtanDown ^ 2)) = q11EdgeS004G035082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0AtanDown ^ 2) 2 q11EdgeS004G035082E0AtanP2 q11EdgeS004G035082E0AtanP3 q11EdgeS004G035082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_059fa052dbeedbdb : q11EdgeS004G035082E0AtanP4 = N3.frac (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanP4_exact : (q11EdgeS004G035082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G035082E0AtanP4 = N3.frac (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_059fa052dbeedbdb
  have hBridge2 : q11EdgeS004G035082E0AtanP3 = N3.frac (69119717450946521788866075638768494094773722559709775011630640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f84e35a54b55d6e
  have hBridge3 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge10 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69119717450946521788866075638768494094773722559709775011630640625 : Int) * (4103936679978429843025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0AtanP3 * (q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E0AtanP3 * (q11EdgeS004G035082E0AtanDown ^ 2)) = q11EdgeS004G035082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0AtanDown ^ 2) 3 q11EdgeS004G035082E0AtanP3 q11EdgeS004G035082E0AtanP4 q11EdgeS004G035082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_331f9b668abe4e29 : q11EdgeS004G035082E0AtanP5 = N3.frac (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanP5_exact : (q11EdgeS004G035082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G035082E0AtanP5 = N3.frac (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_331f9b668abe4e29
  have hBridge2 : q11EdgeS004G035082E0AtanP4 = N3.frac (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_059fa052dbeedbdb
  have hBridge3 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge10 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283662943756684608332262140084280353885124816499627806102060374015392819630998937890625 : Int) * (4103936679978429843025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0AtanP4 * (q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E0AtanP4 * (q11EdgeS004G035082E0AtanDown ^ 2)) = q11EdgeS004G035082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0AtanDown ^ 2) 4 q11EdgeS004G035082E0AtanP4 q11EdgeS004G035082E0AtanP5 q11EdgeS004G035082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0e43caaf3d989b05 : q11EdgeS004G035082E0AtanP6 = N3.frac (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanP6_exact : (q11EdgeS004G035082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G035082E0AtanP6 = N3.frac (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e43caaf3d989b05
  have hBridge2 : q11EdgeS004G035082E0AtanP5 = N3.frac (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_331f9b668abe4e29
  have hBridge3 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64061975305 : Int) * (64061975305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103936679978429843025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E0AtanDown ^ 2) = (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanDown) := pow_two q11EdgeS004G035082E0AtanDown
  have hBridge10 : (q11EdgeS004G035082E0AtanDown ^ 2) = N3.frac (4103936679978429843025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1164134759633716305101381940859883148394076873847881066400808350689593171953841372064649256958640943369140625 : Int) * (4103936679978429843025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E0AtanP5 * (q11EdgeS004G035082E0AtanDown ^ 2)) = N3.frac (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E0AtanP5 * (q11EdgeS004G035082E0AtanDown ^ 2)) = q11EdgeS004G035082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E0AtanDown ^ 2) 5 q11EdgeS004G035082E0AtanP5 q11EdgeS004G035082E0AtanP6 q11EdgeS004G035082E0AtanP5_exact hBridge19
def q11EdgeS004G035082E0AtanSeries : QI := ⟨((1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995 : Rat) / (9009 * 2 ^ 520)), ((1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G035082E0AtanShifted : QI := ⟨((7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G035082E0AtanPositive : QI := ⟨((3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651 : Rat) / (859165191650390625 * 2 ^ 520)), ((15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082E0AtanValue : QI := ⟨((576666628311 : Rat) / 549755813888), ((72083328539 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_4848dfa295d76b0c : q11EdgeS004G035082E0AtanSeries.lo = N3.frac (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7ca134e95b4e26b : q11EdgeS004G035082E0AtanSeries.hi = N3.frac (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanSeries_exact : atser q11EdgeS004G035082E0AtanRatio = q11EdgeS004G035082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082E0AtanRatio q11EdgeS004G035082E0AtanDown q11EdgeS004G035082E0AtanUp q11EdgeS004G035082E0AtanH0 q11EdgeS004G035082E0AtanP6 q11EdgeS004G035082E0AtanSeries
    q11EdgeS004G035082E0AtanDown_exact q11EdgeS004G035082E0AtanUp_exact q11EdgeS004G035082E0AtanH0_exact q11EdgeS004G035082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E0AtanDown = N3.frac (64061975305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082E0AtanUp = N3.frac (32030987653) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082E0AtanH0 = N3.frac (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0867b808ef1617d9
  have hBridge7 : q11EdgeS004G035082E0AtanP6 = N3.frac (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e43caaf3d989b05
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64061975305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64061975305 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (64061975305 : Int) * (1787478344234676947395361760132660103544688635118693461913416070294439839999877397822177553851306994004440175053511832851793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (114509393546584163728694449149159805077238586306887896300962218343392549108880297062311999236147736291886229554627952089676850890971865 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanH0) = N3.frac (114509393546584163728694449149159805077238586306887896300962218343392549108880297062311999236147736291886229554627952089676850890971865) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64061975305 : Int) * (4777535340498681139714279311580811391454557331333034391350676905171928878267651499499708891117627946121503994784490551347900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (306058351001791277557445416014362339871224539789563551909422769494157934578798641541296570837466415334613659443342882497455029287818603515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanP6) = N3.frac (306058351001791277557445416014362339871224539789563551909422769494157934578798641541296570837466415334613659443342882497455029287818603515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (306058351001791277557445416014362339871224539789563551909422769494157934578798641541296570837466415334613659443342882497455029287818603515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (306058351001791277557445416014362339871224539789563551909422769494157934578798641541296570837466415334613659443342882497455029287818603515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanP6) / (13 : Rat)) = N3.frac (306058351001791277557445416014362339871224539789563551909422769494157934578798641541296570837466415334613659443342882497455029287818603515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((114509393546584163728694449149159805077238586306887896300962218343392549108880297062311999236147736291886229554627952089676850890971865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (306058351001791277557445416014362339871224539789563551909422769494157934578798641541296570837466415334613659443342882497455029287818603515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanH0) - ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanP6) / (13 : Rat))) = N3.frac (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((114509393546584163728694449149159805077238586306887896300962218343392549108880297062311999236147736291886229554627952089676850890971865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (306058351001791277557445416014362339871224539789563551909422769494157934578798641541296570837466415334613659443342882497455029287818603515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1799633711809419267015626271266190685197825635118793819825773041845338161349199074465011850839942525268168753044474015709562933007896982854351888318934186925245 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanH0) + ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanP6) / (13 : Rat))) = N3.frac (1799633711809419267015626271266190685197825635118793819825773041845338161349199074465011850839942525268168753044474015709562933007896982854351888318934186925245) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32030987653 : Int) * 1099511627776 - (64061975305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G035082E0AtanUp - q11EdgeS004G035082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1799633711809419267015626271266190685197825635118793819825773041845338161349199074465011850839942525268168753044474015709562933007896982854351888318934186925245 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanH0) + ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G035082E0AtanUp - q11EdgeS004G035082E0AtanDown)) = N3.frac (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082E0AtanSeries.lo = N3.frac (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4848dfa295d76b0c
  have hBridge52 : q11EdgeS004G035082E0AtanSeries.hi = N3.frac (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ca134e95b4e26b
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanH0) - ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanP6) / (13 : Rat))) = q11EdgeS004G035082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanH0) + ((q11EdgeS004G035082E0AtanDown * q11EdgeS004G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G035082E0AtanUp - q11EdgeS004G035082E0AtanDown)) = q11EdgeS004G035082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_781cde92d39cd088 : q11EdgeS004G035082E0AtanShifted.lo = N3.frac (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7bd889b4a5eac97 : q11EdgeS004G035082E0AtanShifted.hi = N3.frac (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanShifted_exact : atanS q11EdgeS004G035082E0AtanReduced = q11EdgeS004G035082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082E0AtanReduced q11EdgeS004G035082E0AtanRatio q11EdgeS004G035082E0AtanIndex q11EdgeS004G035082E0AtanSeries q11EdgeS004G035082E0AtanShifted
    q11EdgeS004G035082E0AtanIndex_exact q11EdgeS004G035082E0AtanRatio_exact q11EdgeS004G035082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082E0AtanSeries.lo = N3.frac (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4848dfa295d76b0c
  have hBridge9 : q11EdgeS004G035082E0AtanSeries.hi = N3.frac (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ca134e95b4e26b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1799633711809418842818751782783479990578479039212590758308560893510255214889240555562114524625025349031121572316022361935030944534661841381681295402349714268995 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G035082E0AtanSeries.lo) = N3.frac (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1799633711837543099705423045278707494641032270367282940493041766943428306398464048460039119311606362950667752212652896532035685273562073667246596481258555120829 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G035082E0AtanSeries.hi) = N3.frac (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082E0AtanShifted.lo = N3.frac (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_781cde92d39cd088
  have hBridge21 : q11EdgeS004G035082E0AtanShifted.hi = N3.frac (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7bd889b4a5eac97
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G035082E0AtanSeries.lo) = q11EdgeS004G035082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G035082E0AtanSeries.hi) = q11EdgeS004G035082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a9427bf9434d68de : q11EdgeS004G035082E0AtanPositive.lo = N3.frac (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a981abb4b7b8897 : q11EdgeS004G035082E0AtanPositive.hi = N3.frac (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E0AtanPositive_exact : atanP q11EdgeS004G035082E0AtanMagnitude = q11EdgeS004G035082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082E0AtanMagnitude q11EdgeS004G035082E0AtanReduced q11EdgeS004G035082E0AtanShifted q11EdgeS004G035082E0AtanPositive
    q11EdgeS004G035082E0AtanReduced_exact q11EdgeS004G035082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E0AtanMagnitude = N3.frac (1839004747562630329) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (1 : Int) * 1057456019375000000 < (1839004747562630329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781548728187630328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082E0AtanShifted.lo = N3.frac (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_781cde92d39cd088
  have hBridge24 : q11EdgeS004G035082E0AtanShifted.hi = N3.frac (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7bd889b4a5eac97
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1538922130556707477148164402590187427456727361437761360099072096118783673827038381051016533247048312159104014676062012538993257826833906311448095557623765325886918248148532781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082E0AtanShifted.hi) = N3.frac (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7694610652770126694995662032389067594435197970469220276518237675598062746497519073934403061725794579553181773725354171734320626839036342446201546383121208681909690942415538463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082E0AtanShifted.lo) = N3.frac (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082E0AtanPositive.lo = N3.frac (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9427bf9434d68de
  have hBridge46 : q11EdgeS004G035082E0AtanPositive.hi = N3.frac (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a981abb4b7b8897
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082E0AtanShifted.hi) = q11EdgeS004G035082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082E0AtanShifted.lo) = q11EdgeS004G035082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082E0AtanValue_exact : atanI q11EdgeS004G035082E0AtanArgument = q11EdgeS004G035082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082E0AtanArgument q11EdgeS004G035082E0AtanMagnitude q11EdgeS004G035082E0AtanPositive q11EdgeS004G035082E0AtanValue
    q11EdgeS004G035082E0AtanMagnitude_exact q11EdgeS004G035082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E0AtanArgument = N3.frac (1839004747562630329) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (1839004747562630329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839004747562630329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082E0AtanPositive.lo = N3.frac (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9427bf9434d68de
  have hBridge10 : q11EdgeS004G035082E0AtanPositive.hi = N3.frac (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a981abb4b7b8897
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1153333256622 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263379107157871124606479216040124645657300022293574677116981543562985924437204332254108932964150048421512806796254191737021006769808318575752477889283961274081172486331826176 rfl
  have hInt13 : (3093352465135391908846429322982892263929159201348623951478484369215739757009901949470704656292929158138231350523508606343052585265112512769972658838099223502810065698280669651 : Int) * 1099511627776 < ((1153333256622 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2685618491495763086088403381831859430574672796986622391728515649954821012743766974240229093212257006755721006934264676235182819652379832025991192615984877125918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G035082E0AtanPositive.lo) = N3.frac (1153333256622) 1099511627776 := root129_rdn_cert (1153333256622 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1153333256624 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1317118034394001940750995651364950700541116187941039424965596225664958269532362462083683296679912630529911245075828092694346272268521257274477939602286318205000089241839992831 rfl
  have hInt17 : (15466762325690370235051031535442671717761606908409505883275343971556559334408320008512148059403617054595853502926909099055339433963958724660207321256048439226618820552362194657 : Int) * 1099511627776 ≤ (1153333256624 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13427869958874169112723417337994969680618747908459945919261889741924076416372494070388006834202122645356257823576766247166672859842419495734240412924057873794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G035082E0AtanPositive.hi) = N3.frac (1153333256624) 1099511627776 := root129_rup_cert (1153333256624 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082E0AtanValue.lo = N3.frac (576666628311) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G035082E0AtanValue.hi = N3.frac (72083328539) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153333256622 : Int) * 549755813888 = (576666628311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082E0AtanPositive.lo) = q11EdgeS004G035082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1153333256624 : Int) * 68719476736 = (72083328539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082E0AtanPositive.hi) = q11EdgeS004G035082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082E0 : EV := ⟨⟨((580116079113 : Rat) / 1099511627776), ((290058039559 : Rat) / 549755813888)⟩, ⟨((384435979351 : Rat) / 549755813888), ((768871958703 : Rat) / 1099511627776)⟩, ⟨((576666628311 : Rat) / 549755813888), ((72083328539 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G035082E0AtU_exact : edge q11EdgeS004G035082E0U q11EdgeS004G035082Y = q11EdgeS004G035082E0 := by
  refine q11Edge082_exact q11EdgeS004G035082E0U q11EdgeS004G035082Y q11EdgeS004G035082E0LogArgument q11EdgeS004G035082E0AtanArgument q11EdgeS004G035082E0LogValue q11EdgeS004G035082E0AtanValue q11EdgeS004G035082E0
    q11EdgeS004G035082E0LogArgument_exact q11EdgeS004G035082E0AtanArgument_exact q11EdgeS004G035082E0LogValue_exact q11EdgeS004G035082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E0U = N3.frac (1839004747562630329) (1054187765894605000) := rfl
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
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (1839004747562630329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839004747562630329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082E0LogValue.lo = N3.frac (384435979351) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G035082E0LogValue.hi = N3.frac (768871958703) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (384435979351 : Int) * (549755813888 : Int) = (384435979351 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.lo) = N3.frac (384435979351) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (768871958703 : Int) * (1099511627776 : Int) = (768871958703 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.hi) = N3.frac (768871958703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082E0AtanValue.lo = N3.frac (576666628311) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G035082E0AtanValue.hi = N3.frac (72083328539) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((384435979351 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-165319834537 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.lo) - (1 : Rat)) = N3.frac (-165319834537) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1839004747562630329 : Int) * (-165319834537 : Int) * (579545853230160980203274240000 : Int) = (-304023960579811500034777872673 : Int) * 1054187765894605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.lo) - (1 : Rat))) = N3.frac (-304023960579811500034777872673) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (576666628311 : Int) * (14488646330754024505081856 : Int) = (15244989932003818488140625 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.lo) = N3.frac (15244989932003818488140625) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-304023960579811500034777872673 : Int) * 14488646330754024505081856 + (15244989932003818488140625 : Int) * 579545853230160980203274240000) * (579545853230160980203274240000 : Int) = (305775636700341239490847127327 : Int) * 579545853230160980203274240000 * 14488646330754024505081856 := rfl
  have hBridge57 : ((q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.lo)) = N3.frac (305775636700341239490847127327) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((768871958703 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-330639669073 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.hi) - (1 : Rat)) = N3.frac (-330639669073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1839004747562630329 : Int) * (-330639669073 : Int) * (1159091706460321960406548480000 : Int) = (-608047921157783995321993115017 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.hi) - (1 : Rat))) = N3.frac (-608047921157783995321993115017) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1811080791344253063135232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (72083328539 : Int) * (1811080791344253063135232 : Int) = (1905623741503781861078125 : Int) * 210837553178921 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.hi) = N3.frac (1905623741503781861078125) (1811080791344253063135232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1811080791344253063135232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-608047921157783995321993115017 : Int) * 1811080791344253063135232 + (1905623741503781861078125 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (611551273404636395768006884983 : Int) * 1159091706460321960406548480000 * 1811080791344253063135232 := rfl
  have hBridge77 : ((q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.hi)) = N3.frac (611551273404636395768006884983) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (579545853230160980203274240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (580116079113 : Int) * 579545853230160980203274240000 ≤ (305775636700341239490847127327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555847977914512587008352714752 rfl
  have hInt80 : (305775636700341239490847127327 : Int) * 1099511627776 < ((580116079113 : Int)+1) * 579545853230160980203274240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23697875315648393194921525247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.lo))) = N3.frac (580116079113) 1099511627776 := root129_rdn_cert (580116079113 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((580116079118 : Int)-1) * 1159091706460321960406548480000 < (611551273404636395768006884983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822706611797188262257447927807 rfl
  have hInt84 : (611551273404636395768006884983 : Int) * 1099511627776 ≤ (580116079118 : Int) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336385094663133698149100552192 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.hi))) = N3.frac (580116079118) 1099511627776 := root129_rup_cert (580116079118 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082E0.g.lo = N3.frac (580116079113) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (580116079113 : Int) * 1099511627776 = (580116079113 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.lo))) = q11EdgeS004G035082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082E0.g.hi = N3.frac (290058039559) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (580116079118 : Int) * 549755813888 = (290058039559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E0AtanValue.hi))) = q11EdgeS004G035082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082E0.l.lo = N3.frac (384435979351) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (384435979351 : Int) * 549755813888 = (384435979351 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.lo) = q11EdgeS004G035082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082E0.l.hi = N3.frac (768871958703) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (768871958703 : Int) * 1099511627776 = (768871958703 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E0LogValue.hi) = q11EdgeS004G035082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082E0.a.lo = N3.frac (576666628311) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (576666628311 : Int) * 549755813888 = (576666628311 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G035082E0AtanValue.lo = q11EdgeS004G035082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082E0.a.hi = N3.frac (72083328539) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (72083328539 : Int) * 68719476736 = (72083328539 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G035082E0AtanValue.hi = q11EdgeS004G035082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082E0_exact : edge (q11EdgeS004G035082X) q11EdgeS004G035082Y = q11EdgeS004G035082E0 := by
  rw [q11EdgeS004G035082E0U_exact]
  exact q11EdgeS004G035082E0AtU_exact

end Li2Lean.P0.Q11Data
end
