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
def q11EdgeS004G035082P00U : Rat := ((1575457806088979079 : Rat) / 1054187765894605000)
def q11EdgeS004G035082P00LogArgument : Rat := ((3600280531679119580561023624499688241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082P00AtanArgument : Rat := ((1575457806088979079 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082P00U_exact : q11EdgeS004G035082X - pinnedEdge 0 = q11EdgeS004G035082P00U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (8 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (1575457806088979079 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 0) = N3.frac (1575457806088979079) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P00U = N3.frac (1575457806088979079) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1575457806088979079 : Int) * 1054187765894605000 = (1575457806088979079 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 0) = q11EdgeS004G035082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P00LogArgument_exact : q11EdgeS004G035082P00U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P00LogArgument := by
  have hBridge1 : q11EdgeS004G035082P00U = N3.frac (1575457806088979079) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1575457806088979079 : Int) * (1575457806088979079 : Int) * (1111311845761858516815968106025000000 : Int) = (2482067298766699205170398624499688241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082P00U * q11EdgeS004G035082P00U) = N3.frac (2482067298766699205170398624499688241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00U ^ 2) = (q11EdgeS004G035082P00U * q11EdgeS004G035082P00U) := pow_two q11EdgeS004G035082P00U
  have hBridge8 : (q11EdgeS004G035082P00U ^ 2) = N3.frac (2482067298766699205170398624499688241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2482067298766699205170398624499688241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (3600280531679119580561023624499688241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P00U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (3600280531679119580561023624499688241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P00LogArgument = N3.frac (3600280531679119580561023624499688241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3600280531679119580561023624499688241 : Int) * 1111311845761858516815968106025000000 = (3600280531679119580561023624499688241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082P00U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P00AtanArgument_exact : q11EdgeS004G035082P00U / q11EdgeS004G035082Y = q11EdgeS004G035082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P00U = N3.frac (1575457806088979079) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1575457806088979079 : Int) * 210837553178921 * (1057456019375000000 : Int) = (1575457806088979079 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P00U / q11EdgeS004G035082Y) = N3.frac (1575457806088979079) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P00AtanArgument = N3.frac (1575457806088979079) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1575457806088979079 : Int) * 1057456019375000000 = (1575457806088979079 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082P00U / q11EdgeS004G035082Y) = q11EdgeS004G035082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P00LogK : Int := 2
def q11EdgeS004G035082P00LogDown : Rat := ((222628234535 : Rat) / 274877906944)
def q11EdgeS004G035082P00LogUp : Rat := ((890512938141 : Rat) / 1099511627776)
def q11EdgeS004G035082P00LogY : Rat := ((-52249672409 : Rat) / 497506141479)
theorem q11EdgeS004G035082P00LogK_exact : logRed q11EdgeS004G035082P00LogArgument = q11EdgeS004G035082P00LogK := by
  have hBridge1 : q11EdgeS004G035082P00LogArgument = N3.frac (3600280531679119580561023624499688241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-373402764177540916098269076771254639 : Int) * 3600280531679119580561023624499688241 + (1209700686148944219821923582948083357 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P00LogArgument.num = (3600280531679119580561023624499688241 : Int) ∧ q11EdgeS004G035082P00LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (-373402764177540916098269076771254639) (1209700686148944219821923582948083357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 3600280531679119580561023624499688241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3600280531679119580561023624499688241 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3600280531679119580561023624499688241 = 121 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3600280531679119580561023624499688241 : Int) * 1 * (4445247383047434067263872424100000000 : Int) = (3600280531679119580561023624499688241 : Int) * 1111311845761858516815968106025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P00LogArgument / pow2z (2 : Int)) = N3.frac (3600280531679119580561023624499688241) (4445247383047434067263872424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (3600280531679119580561023624499688241 : Int) * 3 ≤ (4 : Int) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6980147937152377527372418822900935277 rfl
  have hBridge42 : (q11EdgeS004G035082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4445247383047434067263872424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4445247383047434067263872424099999999 rfl
  have hInt45 : (2 : Int) * 4445247383047434067263872424100000000 ≤ (3600280531679119580561023624499688241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1910346828942490607155326025299064723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 119 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3600280531679119580561023624499688241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G035082P00LogDown_exact : rdn (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK) = q11EdgeS004G035082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogArgument = N3.frac (3600280531679119580561023624499688241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4445247383047434067263872424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3600280531679119580561023624499688241 : Int) * 1 * (4445247383047434067263872424100000000 : Int) = (3600280531679119580561023624499688241 : Int) * 1111311845761858516815968106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK) = N3.frac (3600280531679119580561023624499688241) (4445247383047434067263872424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4445247383047434067263872424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (890512938140 : Int) * 4445247383047434067263872424100000000 ≤ (3600280531679119580561023624499688241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34966306124029615028466292436182016 rfl
  have hInt18 : (3600280531679119580561023624499688241 : Int) * 1099511627776 < ((890512938140 : Int)+1) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4410281076923404452235406131663817983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK)) = N3.frac (890512938140) 1099511627776 := root129_rdn_cert (890512938140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P00LogDown = N3.frac (222628234535) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (890512938140 : Int) * 274877906944 = (222628234535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK)) = q11EdgeS004G035082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P00LogUp_exact : rup (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK) = q11EdgeS004G035082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogArgument = N3.frac (3600280531679119580561023624499688241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4445247383047434067263872424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3600280531679119580561023624499688241 : Int) * 1 * (4445247383047434067263872424100000000 : Int) = (3600280531679119580561023624499688241 : Int) * 1111311845761858516815968106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK) = N3.frac (3600280531679119580561023624499688241) (4445247383047434067263872424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4445247383047434067263872424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((890512938141 : Int)-1) * 4445247383047434067263872424100000000 < (3600280531679119580561023624499688241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34966306124029615028466292436182015 rfl
  have hInt18 : (3600280531679119580561023624499688241 : Int) * 1099511627776 ≤ (890512938141 : Int) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4410281076923404452235406131663817984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK)) = N3.frac (890512938141) 1099511627776 := root129_rup_cert (890512938141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P00LogUp = N3.frac (890512938141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (890512938141 : Int) * 1099511627776 = (890512938141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P00LogArgument / pow2z q11EdgeS004G035082P00LogK)) = q11EdgeS004G035082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P00LogY_exact : logCoordinate q11EdgeS004G035082P00LogDown = q11EdgeS004G035082P00LogY := by
  have hBridge1 : q11EdgeS004G035082P00LogDown = N3.frac (222628234535) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((222628234535 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-52249672409 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P00LogDown - (1 : Rat)) = N3.frac (-52249672409) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((222628234535 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (497506141479 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P00LogDown + (1 : Rat)) = N3.frac (497506141479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52249672409 : Int) * 274877906944 * (497506141479 : Int) = (-52249672409 : Int) * 274877906944 * (497506141479 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P00LogDown - (1 : Rat)) / (q11EdgeS004G035082P00LogDown + (1 : Rat))) = N3.frac (-52249672409) (497506141479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P00LogDown = ((q11EdgeS004G035082P00LogDown - (1 : Rat)) / (q11EdgeS004G035082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P00LogDown = N3.frac (-52249672409) (497506141479) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt23 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52249672409 : Int) * 497506141479 = (-52249672409 : Int) * 497506141479 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P00LogDown = q11EdgeS004G035082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P00LogH0 : Rat := ((3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828 : Rat) / 3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115)
def q11EdgeS004G035082P00LogH1 : Rat := ((4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273 : Rat) / 14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515)
def q11EdgeS004G035082P00LogH2 : Rat := ((11887314809790737578309301279684782515008142386535541622454758243344928 : Rat) / 58967974795824906888505396314179906296356685610286913049457236984649915)
def q11EdgeS004G035082P00LogH3 : Rat := ((6865852032658134336480433570034774222010508669 : Rat) / 47648509030425625346826909152700430119841753263)
def q11EdgeS004G035082P00LogH4 : Rat := ((3083284201239260101180 : Rat) / 27501373423258084923049)
def q11EdgeS004G035082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P00LogP1 : Rat := ((2730028266847815863281 : Rat) / 247512360809322764307441)
def q11EdgeS004G035082P00LogP2 : Rat := ((7453054337788089298959434739522907284084961 : Rat) / 61262368753404375445920311767757695868367968481)
def q11EdgeS004G035082P00LogP3 : Rat := ((20347049016514213401763391935316695498737630484639040322364217041 : Rat) / 15163193518926404628472816195074833047634576299788063355574718081767121)
def q11EdgeS004G035082P00LogP4 : Rat := ((55548018962021854304726894088073712194611976047322309922222694849469468107519066371521 : Rat) / 3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361)
def q11EdgeS004G035082P00LogP5 : Rat := ((151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401 : Rat) / 928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201)
def q11EdgeS004G035082P00LogP6 : Rat := ((414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681 : Rat) / 229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641)
theorem q11EdgeS004G035082P00LogH6_exact : hsum (q11EdgeS004G035082P00LogY ^ 2) 6 0 = q11EdgeS004G035082P00LogH6 := by
  have hBridge1 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt2 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge6 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge8 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P00LogH5_exact : hsum (q11EdgeS004G035082P00LogY ^ 2) 5 1 = q11EdgeS004G035082P00LogH5 := by
  have hBridge1 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt2 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge6 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge8 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2730028266847815863281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 247512360809322764307441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH6)) = q11EdgeS004G035082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 5 0 q11EdgeS004G035082P00LogH6 q11EdgeS004G035082P00LogH5 q11EdgeS004G035082P00LogH6_exact hBridge32
theorem q11EdgeS004G035082P00LogH4_exact : hsum (q11EdgeS004G035082P00LogY ^ 2) 4 2 = q11EdgeS004G035082P00LogH4 := by
  have hBridge1 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt2 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge6 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge8 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogH4 = N3.frac (3083284201239260101180) (27501373423258084923049) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2730028266847815863281 : Int) * (1 : Int) * (247512360809322764307441 : Int) = (248184387895255987571 : Int) * 247512360809322764307441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH5) = N3.frac (248184387895255987571) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27501373423258084923049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247512360809322764307441 + (248184387895255987571 : Int) * 9) * (27501373423258084923049 : Int) = (3083284201239260101180 : Int) * 9 * 247512360809322764307441 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH5)) = N3.frac (3083284201239260101180) (27501373423258084923049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27501373423258084923049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27501373423258084923049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3083284201239260101180 : Int) * 27501373423258084923049 = (3083284201239260101180 : Int) * 27501373423258084923049 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH5)) = q11EdgeS004G035082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 4 1 q11EdgeS004G035082P00LogH5 q11EdgeS004G035082P00LogH4 q11EdgeS004G035082P00LogH5_exact hBridge32
theorem q11EdgeS004G035082P00LogH3_exact : hsum (q11EdgeS004G035082P00LogY ^ 2) 3 3 = q11EdgeS004G035082P00LogH3 := by
  have hBridge1 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt2 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge6 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge8 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogH3 = N3.frac (6865852032658134336480433570034774222010508669) (47648509030425625346826909152700430119841753263) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P00LogH4 = N3.frac (3083284201239260101180) (27501373423258084923049) := rfl
  have hInt19 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27501373423258084923049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6806929861489375049546701307528632874263107609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2730028266847815863281 : Int) * (3083284201239260101180 : Int) * (6806929861489375049546701307528632874263107609 : Int) = (8417453024108469561961751786591621106771580 : Int) * 247512360809322764307441 * 27501373423258084923049 := rfl
  have hBridge23 : ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH4) = N3.frac (8417453024108469561961751786591621106771580) (6806929861489375049546701307528632874263107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6806929861489375049546701307528632874263107609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47648509030425625346826909152700430119841753263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6806929861489375049546701307528632874263107609 + (8417453024108469561961751786591621106771580 : Int) * 7) * (47648509030425625346826909152700430119841753263 : Int) = (6865852032658134336480433570034774222010508669 : Int) * 7 * 6806929861489375049546701307528632874263107609 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH4)) = N3.frac (6865852032658134336480433570034774222010508669) (47648509030425625346826909152700430119841753263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47648509030425625346826909152700430119841753263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47648509030425625346826909152700430119841753263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6865852032658134336480433570034774222010508669 : Int) * 47648509030425625346826909152700430119841753263 = (6865852032658134336480433570034774222010508669 : Int) * 47648509030425625346826909152700430119841753263 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH4)) = q11EdgeS004G035082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 3 2 q11EdgeS004G035082P00LogH4 q11EdgeS004G035082P00LogH3 q11EdgeS004G035082P00LogH4_exact hBridge32
theorem q11EdgeS004G035082P00LogH2_exact : hsum (q11EdgeS004G035082P00LogY ^ 2) 2 4 = q11EdgeS004G035082P00LogH2 := by
  have hBridge1 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt2 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge6 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge8 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogH2 = N3.frac (11887314809790737578309301279684782515008142386535541622454758243344928) (58967974795824906888505396314179906296356685610286913049457236984649915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P00LogH3 = N3.frac (6865852032658134336480433570034774222010508669) (47648509030425625346826909152700430119841753263) := rfl
  have hInt19 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47648509030425625346826909152700430119841753263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11793594959164981377701079262835981259271337122057382609891447396929983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2730028266847815863281 : Int) * (6865852032658134336480433570034774222010508669 : Int) * (11793594959164981377701079262835981259271337122057382609891447396929983 : Int) = (18743970125151240121644403369760251147361052895631802512662169282989 : Int) * 247512360809322764307441 * 47648509030425625346826909152700430119841753263 := rfl
  have hBridge23 : ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH3) = N3.frac (18743970125151240121644403369760251147361052895631802512662169282989) (11793594959164981377701079262835981259271337122057382609891447396929983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11793594959164981377701079262835981259271337122057382609891447396929983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58967974795824906888505396314179906296356685610286913049457236984649915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11793594959164981377701079262835981259271337122057382609891447396929983 + (18743970125151240121644403369760251147361052895631802512662169282989 : Int) * 5) * (58967974795824906888505396314179906296356685610286913049457236984649915 : Int) = (11887314809790737578309301279684782515008142386535541622454758243344928 : Int) * 5 * 11793594959164981377701079262835981259271337122057382609891447396929983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH3)) = N3.frac (11887314809790737578309301279684782515008142386535541622454758243344928) (58967974795824906888505396314179906296356685610286913049457236984649915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58967974795824906888505396314179906296356685610286913049457236984649915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58967974795824906888505396314179906296356685610286913049457236984649915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11887314809790737578309301279684782515008142386535541622454758243344928 : Int) * 58967974795824906888505396314179906296356685610286913049457236984649915 = (11887314809790737578309301279684782515008142386535541622454758243344928 : Int) * 58967974795824906888505396314179906296356685610286913049457236984649915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH3)) = q11EdgeS004G035082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 2 3 q11EdgeS004G035082P00LogH3 q11EdgeS004G035082P00LogH2 q11EdgeS004G035082P00LogH3_exact hBridge32
theorem q11EdgeS004G035082P00LogH1_exact : hsum (q11EdgeS004G035082P00LogY ^ 2) 1 5 = q11EdgeS004G035082P00LogH1 := by
  have hBridge1 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt2 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge6 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge8 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogH1 = N3.frac (4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273) (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P00LogH2 = N3.frac (11887314809790737578309301279684782515008142386535541622454758243344928) (58967974795824906888505396314179906296356685610286913049457236984649915) := rfl
  have hInt19 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58967974795824906888505396314179906296356685610286913049457236984649915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2730028266847815863281 : Int) * (11887314809790737578309301279684782515008142386535541622454758243344928 : Int) * (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) = (32452705447647381201328531475161455440902669850915089019105788121958548062182479205372788768 : Int) * 247512360809322764307441 * 58967974795824906888505396314179906296356685610286913049457236984649915 := rfl
  have hBridge23 : ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH2) = N3.frac (32452705447647381201328531475161455440902669850915089019105788121958548062182479205372788768) (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 + (32452705447647381201328531475161455440902669850915089019105788121958548062182479205372788768 : Int) * 3) * (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) = (4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273 : Int) * 3 * 14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH2)) = N3.frac (4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273) (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273 : Int) * 14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 = (4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273 : Int) * 14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH2)) = q11EdgeS004G035082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 1 4 q11EdgeS004G035082P00LogH2 q11EdgeS004G035082P00LogH1 q11EdgeS004G035082P00LogH2_exact hBridge32
theorem q11EdgeS004G035082P00LogH0_exact : hsum (q11EdgeS004G035082P00LogY ^ 2) 0 6 = q11EdgeS004G035082P00LogH0 := by
  have hBridge1 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt2 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge6 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge8 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P00LogH0 = N3.frac (3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828) (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P00LogH1 = N3.frac (4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273) (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515) := rfl
  have hInt19 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2730028266847815863281 : Int) * (4897553590067402453908911850378162270309764123996359964232633964147492816898008204526310961273 : Int) * (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) = (13370459739286009169297047139272787700448081385815767129535296372531802830189712663226869355430816481927921453716713 : Int) * 247512360809322764307441 * 14595302653859265218122749956709002444606584362436334625640584528076602806507477175962814517515 := rfl
  have hBridge23 : ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH1) = N3.frac (13370459739286009169297047139272787700448081385815767129535296372531802830189712663226869355430816481927921453716713) (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 + (13370459739286009169297047139272787700448081385815767129535296372531802830189712663226869355430816481927921453716713 : Int) * 1) * (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) = (3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828 : Int) * 1 * 3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH1)) = N3.frac (3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828) (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828 : Int) * 3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 = (3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828 : Int) * 3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P00LogY ^ 2) * q11EdgeS004G035082P00LogH1)) = q11EdgeS004G035082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 0 5 q11EdgeS004G035082P00LogH1 q11EdgeS004G035082P00LogH0 q11EdgeS004G035082P00LogH1_exact hBridge32
theorem q11EdgeS004G035082P00LogP0_exact : (q11EdgeS004G035082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P00LogP0 := by
  have hBridge1 : q11EdgeS004G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P00LogP1_exact : (q11EdgeS004G035082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P00LogP1 := by
  have hBridge1 : q11EdgeS004G035082P00LogP1 = N3.frac (2730028266847815863281) (247512360809322764307441) := rfl
  have hBridge2 : q11EdgeS004G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt4 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge8 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge10 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2730028266847815863281 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 1 * 247512360809322764307441 := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogP0 * (q11EdgeS004G035082P00LogY ^ 2)) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2730028266847815863281 : Int) * 247512360809322764307441 = (2730028266847815863281 : Int) * 247512360809322764307441 := rfl
  have hBridge19 : (q11EdgeS004G035082P00LogP0 * (q11EdgeS004G035082P00LogY ^ 2)) = q11EdgeS004G035082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 0 q11EdgeS004G035082P00LogP0 q11EdgeS004G035082P00LogP1 q11EdgeS004G035082P00LogP0_exact hBridge19
theorem q11EdgeS004G035082P00LogP2_exact : (q11EdgeS004G035082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P00LogP2 := by
  have hBridge1 : q11EdgeS004G035082P00LogP2 = N3.frac (7453054337788089298959434739522907284084961) (61262368753404375445920311767757695868367968481) := rfl
  have hBridge2 : q11EdgeS004G035082P00LogP1 = N3.frac (2730028266847815863281) (247512360809322764307441) := rfl
  have hBridge3 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt4 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge8 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge10 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge9.trans hBridge8
  have hInt11 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61262368753404375445920311767757695868367968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2730028266847815863281 : Int) * (2730028266847815863281 : Int) * (61262368753404375445920311767757695868367968481 : Int) = (7453054337788089298959434739522907284084961 : Int) * 247512360809322764307441 * 247512360809322764307441 := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogP1 * (q11EdgeS004G035082P00LogY ^ 2)) = N3.frac (7453054337788089298959434739522907284084961) (61262368753404375445920311767757695868367968481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61262368753404375445920311767757695868367968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61262368753404375445920311767757695868367968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7453054337788089298959434739522907284084961 : Int) * 61262368753404375445920311767757695868367968481 = (7453054337788089298959434739522907284084961 : Int) * 61262368753404375445920311767757695868367968481 := rfl
  have hBridge19 : (q11EdgeS004G035082P00LogP1 * (q11EdgeS004G035082P00LogY ^ 2)) = q11EdgeS004G035082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 1 q11EdgeS004G035082P00LogP1 q11EdgeS004G035082P00LogP2 q11EdgeS004G035082P00LogP1_exact hBridge19
theorem q11EdgeS004G035082P00LogP3_exact : (q11EdgeS004G035082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P00LogP3 := by
  have hBridge1 : q11EdgeS004G035082P00LogP3 = N3.frac (20347049016514213401763391935316695498737630484639040322364217041) (15163193518926404628472816195074833047634576299788063355574718081767121) := rfl
  have hBridge2 : q11EdgeS004G035082P00LogP2 = N3.frac (7453054337788089298959434739522907284084961) (61262368753404375445920311767757695868367968481) := rfl
  have hBridge3 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt4 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge8 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge10 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge9.trans hBridge8
  have hInt11 : (61262368753404375445920311767757695868367968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15163193518926404628472816195074833047634576299788063355574718081767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7453054337788089298959434739522907284084961 : Int) * (2730028266847815863281 : Int) * (15163193518926404628472816195074833047634576299788063355574718081767121 : Int) = (20347049016514213401763391935316695498737630484639040322364217041 : Int) * 61262368753404375445920311767757695868367968481 * 247512360809322764307441 := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogP2 * (q11EdgeS004G035082P00LogY ^ 2)) = N3.frac (20347049016514213401763391935316695498737630484639040322364217041) (15163193518926404628472816195074833047634576299788063355574718081767121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15163193518926404628472816195074833047634576299788063355574718081767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15163193518926404628472816195074833047634576299788063355574718081767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20347049016514213401763391935316695498737630484639040322364217041 : Int) * 15163193518926404628472816195074833047634576299788063355574718081767121 = (20347049016514213401763391935316695498737630484639040322364217041 : Int) * 15163193518926404628472816195074833047634576299788063355574718081767121 := rfl
  have hBridge19 : (q11EdgeS004G035082P00LogP2 * (q11EdgeS004G035082P00LogY ^ 2)) = q11EdgeS004G035082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 2 q11EdgeS004G035082P00LogP2 q11EdgeS004G035082P00LogP3 q11EdgeS004G035082P00LogP2_exact hBridge19
theorem q11EdgeS004G035082P00LogP4_exact : (q11EdgeS004G035082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P00LogP4 := by
  have hBridge1 : q11EdgeS004G035082P00LogP4 = N3.frac (55548018962021854304726894088073712194611976047322309922222694849469468107519066371521) (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361) := rfl
  have hBridge2 : q11EdgeS004G035082P00LogP3 = N3.frac (20347049016514213401763391935316695498737630484639040322364217041) (15163193518926404628472816195074833047634576299788063355574718081767121) := rfl
  have hBridge3 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt4 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge8 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge10 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge9.trans hBridge8
  have hInt11 : (15163193518926404628472816195074833047634576299788063355574718081767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20347049016514213401763391935316695498737630484639040322364217041 : Int) * (2730028266847815863281 : Int) * (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 : Int) = (55548018962021854304726894088073712194611976047322309922222694849469468107519066371521 : Int) * 15163193518926404628472816195074833047634576299788063355574718081767121 * 247512360809322764307441 := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogP3 * (q11EdgeS004G035082P00LogY ^ 2)) = N3.frac (55548018962021854304726894088073712194611976047322309922222694849469468107519066371521) (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55548018962021854304726894088073712194611976047322309922222694849469468107519066371521 : Int) * 3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 = (55548018962021854304726894088073712194611976047322309922222694849469468107519066371521 : Int) * 3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 := rfl
  have hBridge19 : (q11EdgeS004G035082P00LogP3 * (q11EdgeS004G035082P00LogY ^ 2)) = q11EdgeS004G035082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 3 q11EdgeS004G035082P00LogP3 q11EdgeS004G035082P00LogP4 q11EdgeS004G035082P00LogP3_exact hBridge19
theorem q11EdgeS004G035082P00LogP5_exact : (q11EdgeS004G035082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P00LogP5 := by
  have hBridge1 : q11EdgeS004G035082P00LogP5 = N3.frac (151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401) (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201) := rfl
  have hBridge2 : q11EdgeS004G035082P00LogP4 = N3.frac (55548018962021854304726894088073712194611976047322309922222694849469468107519066371521) (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361) := rfl
  have hBridge3 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt4 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge8 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge10 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge9.trans hBridge8
  have hInt11 : (3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55548018962021854304726894088073712194611976047322309922222694849469468107519066371521 : Int) * (2730028266847815863281 : Int) * (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 : Int) = (151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401 : Int) * 3753077825278096770374421417439457771470264550340771760879007450076840721673351273819009447361 * 247512360809322764307441 := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogP4 * (q11EdgeS004G035082P00LogY ^ 2)) = N3.frac (151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401) (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401 : Int) * 928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 = (151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401 : Int) * 928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 := rfl
  have hBridge19 : (q11EdgeS004G035082P00LogP4 * (q11EdgeS004G035082P00LogY ^ 2)) = q11EdgeS004G035082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 4 q11EdgeS004G035082P00LogP4 q11EdgeS004G035082P00LogP5 q11EdgeS004G035082P00LogP4_exact hBridge19
theorem q11EdgeS004G035082P00LogP6_exact : (q11EdgeS004G035082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P00LogP6 := by
  have hBridge1 : q11EdgeS004G035082P00LogP6 = N3.frac (414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681) (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641) := rfl
  have hBridge2 : q11EdgeS004G035082P00LogP5 = N3.frac (151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401) (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201) := rfl
  have hBridge3 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hInt4 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge8 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge10 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge9.trans hBridge8
  have hInt11 : (928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151647661933718134411474114231379965533057657061942149249462076780904529037645767776610561995524212888020401 : Int) * (2730028266847815863281 : Int) * (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 : Int) = (414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681 : Int) * 928933152835700708158779475205208755780528109945782409168118955455163618374657997603454587560715232614507109310113201 * 247512360809322764307441 := rfl
  have hBridge15 : (q11EdgeS004G035082P00LogP5 * (q11EdgeS004G035082P00LogY ^ 2)) = N3.frac (414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681) (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681 : Int) * 229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 = (414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681 : Int) * 229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 := rfl
  have hBridge19 : (q11EdgeS004G035082P00LogP5 * (q11EdgeS004G035082P00LogY ^ 2)) = q11EdgeS004G035082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00LogY ^ 2) 5 q11EdgeS004G035082P00LogP5 q11EdgeS004G035082P00LogP6 q11EdgeS004G035082P00LogP5_exact hBridge19
def q11EdgeS004G035082P00LogPositive : QI := ⟨((1292443600907 : Rat) / 1099511627776), ((646221800455 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082P00LogPositive_exact : logPos q11EdgeS004G035082P00LogArgument q11EdgeS004G035082P00LogK = q11EdgeS004G035082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P00LogArgument q11EdgeS004G035082P00LogK q11EdgeS004G035082P00LogDown q11EdgeS004G035082P00LogUp q11EdgeS004G035082P00LogY q11EdgeS004G035082P00LogH0 q11EdgeS004G035082P00LogP6 q11EdgeS004G035082P00LogPositive
    q11EdgeS004G035082P00LogDown_exact q11EdgeS004G035082P00LogUp_exact q11EdgeS004G035082P00LogY_exact q11EdgeS004G035082P00LogH0_exact q11EdgeS004G035082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P00LogDown = N3.frac (222628234535) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G035082P00LogUp = N3.frac (890512938141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082P00LogY = N3.frac (-52249672409) (497506141479) := rfl
  have hBridge7 : q11EdgeS004G035082P00LogH0 = N3.frac (3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828) (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115) := rfl
  have hBridge8 : q11EdgeS004G035082P00LogP6 = N3.frac (414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681) (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (222628234535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222628234534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (497506141479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497506141478 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52249672409 : Int) * 1 < (0 : Int) * 497506141479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52249672408 rfl
  have hBridge16 : q11EdgeS004G035082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082P00LogY) = N3.frac (52249672409) (497506141479) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52249672409) (497506141479))
  have hInt18 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52249672409 : Int) * (3625888276322566540897883895159529060180279620063858469449997900920390318731637481121105820980434498871677790993045828 : Int) * (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 : Int) = (-189451474629487772976018734243402294189135256630355588689302524728828033742143154772723701202050701764527244707587415310124159652 : Int) * 497506141479 * 3612517816583280531728586848020256272479831538678042702320462604547858515901447768457878951625003682389749869539329115 := rfl
  have hBridge22 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0) = N3.frac (-189451474629487772976018734243402294189135256630355588689302524728828033742143154772723701202050701764527244707587415310124159652) (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-189451474629487772976018734243402294189135256630355588689302524728828033742143154772723701202050701764527244707587415310124159652 : Int) * (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 : Int) = (-378902949258975545952037468486804588378270513260711177378605049457656067484286309545447402404101403529054489415174830620248319304 : Int) * 1 * 1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) = N3.frac (-378902949258975545952037468486804588378270513260711177378605049457656067484286309545447402404101403529054489415174830620248319304) (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114387824815797548270881456035013197705322562341423041628113257749460890862343493145983920652048661154662252378627666788056416480681887974394532689500039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52249672409 : Int) * (414002403680432018836992088507168889120215374445173883173339884263344890171064402907513186677329602250075118122449708456954795681 : Int) * (114387824815797548270881456035013197705322562341423041628113257749460890862343493145983920652048661154662252378627666788056416480681887974394532689500039 : Int) = (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529 : Int) * 497506141479 * 229922437692411721639866635072384120592494492600882648546624611605804684736872522659015745291835742706687376592853782281411989179618076628641 := rfl
  have hBridge32 : ((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) = N3.frac (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529) (114387824815797548270881456035013197705322562341423041628113257749460890862343493145983920652048661154662252378627666788056416480681887974394532689500039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (497506141479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52249672409 : Int) * (-52249672409 : Int) * (247512360809322764307441 : Int) = (2730028266847815863281 : Int) * 497506141479 * 497506141479 := rfl
  have hBridge37 : (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) = N3.frac (2730028266847815863281) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082P00LogY ^ 2) = (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogY) := pow_two q11EdgeS004G035082P00LogY
  have hBridge39 : (q11EdgeS004G035082P00LogY ^ 2) = N3.frac (2730028266847815863281) (247512360809322764307441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 247512360809322764307441 - (2730028266847815863281 : Int) * 1) * (247512360809322764307441 : Int) = (244782332542474948444160 : Int) * 1 * 247512360809322764307441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2)) = N3.frac (244782332542474948444160) (247512360809322764307441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (114387824815797548270881456035013197705322562341423041628113257749460890862343493145983920652048661154662252378627666788056416480681887974394532689500039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (247512360809322764307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (113126142392708636443505972446298971228201448604594442894104895821230454525977308703972577240726757149687292283763242448114327364037789825073070882160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (244782332542474948444160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529 : Int) * 247512360809322764307441 * (113126142392708636443505972446298971228201448604594442894104895821230454525977308703972577240726757149687292283763242448114327364037789825073070882160640 : Int) = (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529 : Int) * 114387824815797548270881456035013197705322562341423041628113257749460890862343493145983920652048661154662252378627666788056416480681887974394532689500039 * (244782332542474948444160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))) = N3.frac (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529) (113126142392708636443505972446298971228201448604594442894104895821230454525977308703972577240726757149687292283763242448114327364037789825073070882160640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (113126142392708636443505972446298971228201448604594442894104895821230454525977308703972577240726757149687292283763242448114327364037789825073070882160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529 : Int) * (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) = (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529 : Int) * 1 * 113126142392708636443505972446298971228201448604594442894104895821230454525977308703972577240726757149687292283763242448114327364037789825073070882160640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2)))) = N3.frac (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529) (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G035082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G035082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G035082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((890512938141 : Int) * 274877906944 - (222628234535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G035082P00LogUp - q11EdgeS004G035082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (890512938140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (222628234535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (890512938140 : Int) = (1 : Int) * 1099511627776 * (222628234535 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082P00LogUp - q11EdgeS004G035082P00LogDown) / q11EdgeS004G035082P00LogDown) = N3.frac (1) (890512938140) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8080438742336331174536140889021355087728674900328174492436063987230746751855522050283755517194768367834806591697374460579594811716984987505219348725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-378902949258975545952037468486804588378270513260711177378605049457656067484286309545447402404101403529054489415174830620248319304 : Int) * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 - (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529 : Int) * 1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085) * (8080438742336331174536140889021355087728674900328174492436063987230746751855522050283755517194768367834806591697374460579594811716984987505219348725760 : Int) = (-1703548427638836285104614880632579984536468099539447827527300915628690187491601117529703795755816445702652403208091836474994972543579553606066064716671 : Int) * 1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) = N3.frac (-1703548427638836285104614880632579984536468099539447827527300915628690187491601117529703795755816445702652403208091836474994972543579553606066064716671) (8080438742336331174536140889021355087728674900328174492436063987230746751855522050283755517194768367834806591697374460579594811716984987505219348725760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8080438742336331174536140889021355087728674900328174492436063987230746751855522050283755517194768367834806591697374460579594811716984987505219348725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (770610689386017911389936531927237995884768953354661416286093138430666613755752759006858398169972264083367022676217504556617242023180483580133376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1703548427638836285104614880632579984536468099539447827527300915628690187491601117529703795755816445702652403208091836474994972543579553606066064716671 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8080438742336331174536140889021355087728674900328174492436063987230746751855522050283755517194768367834806591697374460579594811716984987505219348725760) * (770610689386017911389936531927237995884768953354661416286093138430666613755752759006858398169972264083367022676217504556617242023180483580133376000000000000000000000 : Int) = (905830215095207251439311546706729447960227526750257750897216782807175026324566945030376329803712977941699625178776826829453916276593019750957490988791573425579244209 : Int) * 8080438742336331174536140889021355087728674900328174492436063987230746751855522050283755517194768367834806591697374460579594811716984987505219348725760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) + ((q11EdgeS004G035082P00LogK : Rat) * L2.lo)) = N3.frac (905830215095207251439311546706729447960227526750257750897216782807175026324566945030376329803712977941699625178776826829453916276593019750957490988791573425579244209) (770610689386017911389936531927237995884768953354661416286093138430666613755752759006858398169972264083367022676217504556617242023180483580133376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-378902949258975545952037468486804588378270513260711177378605049457656067484286309545447402404101403529054489415174830620248319304 : Int) * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 + (21631489968841148907827353795424308304567697534285605526849446315173744798022199022758751128738134904484694217539976415453444952053778065529 : Int) * 1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085) * (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) = (-11924838993428591015794621866612405184164428080166999397622535198347132419810860333111882172245197617661090552647673466889884854974149985338354896885639 : Int) * 1797249799952489736604108676839904288154188243655644573291447550134915727638540644715334359359405278964890879414455263241933861085 * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) = N3.frac (-11924838993428591015794621866612405184164428080166999397622535198347132419810860333111882172245197617661090552647673466889884854974149985338354896885639) (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (890512938140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11924838993428591015794621866612405184164428080166999397622535198347132419810860333111882172245197617661090552647673466889884854974149985338354896885639 : Int) * 890512938140 + (1 : Int) * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320) * (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) = (-11924838993365073610517505183684484994179225800022056231078664975396019477420954915108396751990137460652282493540495713716267588809567044243593078658951 : Int) * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 * 890512938140 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) + ((q11EdgeS004G035082P00LogUp - q11EdgeS004G035082P00LogDown) / q11EdgeS004G035082P00LogDown)) = N3.frac (-11924838993365073610517505183684484994179225800022056231078664975396019477420954915108396751990137460652282493540495713716267588809567044243593078658951) (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5394274825702125379729555723490665971193382673482629914002651969014666296290269313048008787189805848583569158733522531896320694162263385060933632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11924838993365073610517505183684484994179225800022056231078664975396019477420954915108396751990137460652282493540495713716267588809567044243593078658951 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320) * (5394274825702125379729555723490665971193382673482629914002651969014666296290269313048008787189805848583569158733522531896320694162263385060933632000000000000000000000 : Int) = (6340811505676634131173501322851674191257820568607125905149139580729155684103583853728560695728743051247019838157572765028465975879134105008467087430591744667633607977 : Int) * 56563071196354318221752986223149485614100724302297221447052447910615227262988654351986288620363378574843646141881621224057163682018894912536535441080320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) + ((q11EdgeS004G035082P00LogUp - q11EdgeS004G035082P00LogDown) / q11EdgeS004G035082P00LogDown)) + ((q11EdgeS004G035082P00LogK : Rat) * L2.hi)) = N3.frac (6340811505676634131173501322851674191257820568607125905149139580729155684103583853728560695728743051247019838157572765028465975879134105008467087430591744667633607977) (5394274825702125379729555723490665971193382673482629914002651969014666296290269313048008787189805848583569158733522531896320694162263385060933632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (770610689386017911389936531927237995884768953354661416286093138430666613755752759006858398169972264083367022676217504556617242023180483580133376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1292443600907 : Int) * 770610689386017911389936531927237995884768953354661416286093138430666613755752759006858398169972264083367022676217504556617242023180483580133376000000000000000000000 ≤ (905830215095207251439311546706729447960227526750257750897216782807175026324566945030376329803712977941699625178776826829453916276593019750957490988791573425579244209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524857511707536870081499503882817335082364777984798992147278687351016991408346908088146913152118475819908336380875891092306030781421486892502636350859195917411549184 rfl
  have hInt115 : (905830215095207251439311546706729447960227526750257750897216782807175026324566945030376329803712977941699625178776826829453916276593019750957490988791573425579244209 : Int) * 1099511627776 < ((1292443600907 : Int)+1) * 770610689386017911389936531927237995884768953354661416286093138430666613755752759006858398169972264083367022676217504556617242023180483580133376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245753177678481041308437028044420660802404175369862424138814451079649622347405850918711485017853788263458686295341613464311211241758996687630739649140804082588450815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) + ((q11EdgeS004G035082P00LogK : Rat) * L2.lo))) = N3.frac (1292443600907) 1099511627776 := root129_rdn_cert (1292443600907 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5394274825702125379729555723490665971193382673482629914002651969014666296290269313048008787189805848583569158733522531896320694162263385060933632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1292443600910 : Int)-1) * 5394274825702125379729555723490665971193382673482629914002651969014666296290269313048008787189805848583569158733522531896320694162263385060933632000000000000000000000 < (6340811505676634131173501322851674191257820568607125905149139580729155684103583853728560695728743051247019838157572765028465975879134105008467087430591744667633607977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4082187863109948722886549377007475771055295286519328244529726600460351155250602114458781027123228196607240563646265903768907901419861839787767110417596408755128369151 rfl
  have hInt119 : (6340811505676634131173501322851674191257820568607125905149139580729155684103583853728560695728743051247019838157572765028465975879134105008467087430591744667633607977 : Int) * 1099511627776 ≤ (1292443600910 : Int) * 5394274825702125379729555723490665971193382673482629914002651969014666296290269313048008787189805848583569158733522531896320694162263385060933632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312086962592176656843006346483190200138087386963301669472925368554315141039667198589227760066577651976328595087256628127412792742401545273166521582403591244871630848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) + ((q11EdgeS004G035082P00LogUp - q11EdgeS004G035082P00LogDown) / q11EdgeS004G035082P00LogDown)) + ((q11EdgeS004G035082P00LogK : Rat) * L2.hi))) = N3.frac (1292443600910) 1099511627776 := root129_rup_cert (1292443600910 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082P00LogPositive.lo = N3.frac (1292443600907) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G035082P00LogPositive.hi = N3.frac (646221800455) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1292443600907 : Int) * 1099511627776 = (1292443600907 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) + ((q11EdgeS004G035082P00LogK : Rat) * L2.lo))) = q11EdgeS004G035082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1292443600910 : Int) * 549755813888 = (646221800455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082P00LogY * q11EdgeS004G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P00LogY) * q11EdgeS004G035082P00LogP6) / ((1 : Rat) - (q11EdgeS004G035082P00LogY ^ 2))))) + ((q11EdgeS004G035082P00LogUp - q11EdgeS004G035082P00LogDown) / q11EdgeS004G035082P00LogDown)) + ((q11EdgeS004G035082P00LogK : Rat) * L2.hi))) = q11EdgeS004G035082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082P00LogValue : QI := ⟨((1292443600907 : Rat) / 1099511627776), ((646221800455 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082P00LogValue_exact : logI q11EdgeS004G035082P00LogArgument = q11EdgeS004G035082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P00LogArgument q11EdgeS004G035082P00LogK q11EdgeS004G035082P00LogPositive q11EdgeS004G035082P00LogValue q11EdgeS004G035082P00LogK_exact q11EdgeS004G035082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P00LogArgument = N3.frac (3600280531679119580561023624499688241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (3600280531679119580561023624499688241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3600280531679119580561023624499688240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P00LogPositive.lo = N3.frac (1292443600907) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082P00LogPositive.hi = N3.frac (646221800455) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G035082P00LogValue.lo = N3.frac (1292443600907) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082P00LogValue.hi = N3.frac (646221800455) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1292443600907 : Int) * 1099511627776 = (1292443600907 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082P00LogPositive.lo = q11EdgeS004G035082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (646221800455 : Int) * 549755813888 = (646221800455 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G035082P00LogPositive.hi = q11EdgeS004G035082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P00AtanMagnitude : Rat := ((1575457806088979079 : Rat) / 1057456019375000000)
def q11EdgeS004G035082P00AtanReduced : Rat := ((1057456019375000000 : Rat) / 1575457806088979079)
def q11EdgeS004G035082P00AtanRatio : Rat := ((-496549340766937237 : Rat) / 9474199282480916316)
def q11EdgeS004G035082P00AtanDown : Rat := ((-57626165301 : Rat) / 1099511627776)
def q11EdgeS004G035082P00AtanUp : Rat := ((-14406541325 : Rat) / 274877906944)
def q11EdgeS004G035082P00AtanIndex : Nat := 3
theorem q11EdgeS004G035082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P00AtanArgument = q11EdgeS004G035082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P00AtanArgument = N3.frac (1575457806088979079) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (1575457806088979079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1575457806088979079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P00AtanMagnitude = N3.frac (1575457806088979079) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1575457806088979079 : Int) * 1057456019375000000 = (1575457806088979079 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082P00AtanArgument = q11EdgeS004G035082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P00AtanMagnitude = q11EdgeS004G035082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P00AtanMagnitude = N3.frac (1575457806088979079) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (1 : Int) * 1057456019375000000 < (1575457806088979079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518001786713979078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1575457806088979079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1575457806088979079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1057456019375000000 * (1575457806088979079 : Int) = (1057456019375000000 : Int) * 1 * (1575457806088979079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082P00AtanMagnitude) = N3.frac (1057456019375000000) (1575457806088979079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082P00AtanReduced = N3.frac (1057456019375000000) (1575457806088979079) := rfl
  have hInt14 : (1575457806088979079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1575457806088979079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057456019375000000 : Int) * 1575457806088979079 = (1057456019375000000 : Int) * 1575457806088979079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082P00AtanMagnitude) = q11EdgeS004G035082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082P00AtanIndex_exact : atIdx q11EdgeS004G035082P00AtanReduced = q11EdgeS004G035082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P00AtanReduced = N3.frac (1057456019375000000) (1575457806088979079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1575457806088979079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575457806088979078 rfl
  have hInt12 : (1 : Int) * 1575457806088979079 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6884190348911020921 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1575457806088979079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575457806088979078 rfl
  have hInt24 : (3 : Int) * 1575457806088979079 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3733274736733062763 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1575457806088979079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575457806088979078 rfl
  have hInt36 : (5 : Int) * 1575457806088979079 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582359124555104605 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G035082P00AtanIndex]
theorem q11EdgeS004G035082P00AtanRatio_exact : (q11EdgeS004G035082P00AtanReduced - (q11EdgeS004G035082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P00AtanReduced * ((q11EdgeS004G035082P00AtanIndex : Rat) / 4)) = q11EdgeS004G035082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P00AtanReduced = N3.frac (1057456019375000000) (1575457806088979079) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G035082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1575457806088979079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6301831224355916316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1057456019375000000 : Int) * 4 - (3 : Int) * 1575457806088979079) * (6301831224355916316 : Int) = (-496549340766937237 : Int) * 1575457806088979079 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082P00AtanReduced - ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-496549340766937237) (6301831224355916316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1575457806088979079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (525152602029659693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057456019375000000 : Int) * (3 : Int) * (525152602029659693 : Int) = (264364004843750000 : Int) * 1575457806088979079 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082P00AtanReduced * ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (264364004843750000) (525152602029659693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (525152602029659693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (525152602029659693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 525152602029659693 + (264364004843750000 : Int) * 1) * (525152602029659693 : Int) = (789516606873409693 : Int) * 1 * 525152602029659693 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P00AtanReduced * ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (789516606873409693) (525152602029659693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6301831224355916316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (525152602029659693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9474199282480916316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (789516606873409693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-496549340766937237 : Int) * 525152602029659693 * (9474199282480916316 : Int) = (-496549340766937237 : Int) * 6301831224355916316 * (789516606873409693 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P00AtanReduced - ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P00AtanReduced * ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-496549340766937237) (9474199282480916316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P00AtanRatio = N3.frac (-496549340766937237) (9474199282480916316) := rfl
  have hInt35 : (9474199282480916316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9474199282480916316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-496549340766937237 : Int) * 9474199282480916316 = (-496549340766937237 : Int) * 9474199282480916316 := rfl
  have hBridge38 : ((q11EdgeS004G035082P00AtanReduced - ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P00AtanReduced * ((q11EdgeS004G035082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P00AtanDown_exact : rdn q11EdgeS004G035082P00AtanRatio = q11EdgeS004G035082P00AtanDown := by
  have hBridge1 : q11EdgeS004G035082P00AtanRatio = N3.frac (-496549340766937237) (9474199282480916316) := rfl
  have hInt2 : 0 < (9474199282480916316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57626165301 : Int) * 9474199282480916316 ≤ (-496549340766937237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9105999307866056204 rfl
  have hInt4 : (-496549340766937237 : Int) * 1099511627776 < ((-57626165301 : Int)+1) * 9474199282480916316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368199974614860111 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P00AtanRatio) = N3.frac (-57626165301) 1099511627776 := root129_rdn_cert (-57626165301 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57626165301 : Int) * 1099511627776 = (-57626165301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P00AtanRatio) = q11EdgeS004G035082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P00AtanUp_exact : rup q11EdgeS004G035082P00AtanRatio = q11EdgeS004G035082P00AtanUp := by
  have hBridge1 : q11EdgeS004G035082P00AtanRatio = N3.frac (-496549340766937237) (9474199282480916316) := rfl
  have hInt2 : 0 < (9474199282480916316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57626165300 : Int)-1) * 9474199282480916316 < (-496549340766937237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9105999307866056203 rfl
  have hInt4 : (-496549340766937237 : Int) * 1099511627776 ≤ (-57626165300 : Int) * 9474199282480916316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368199974614860112 rfl
  have hBridge5 : (rup q11EdgeS004G035082P00AtanRatio) = N3.frac (-57626165300) 1099511627776 := root129_rup_cert (-57626165300 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P00AtanUp = N3.frac (-14406541325) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57626165300 : Int) * 274877906944 = (-14406541325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P00AtanRatio) = q11EdgeS004G035082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P00AtanH0 : Rat := ((993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G035082P00AtanH1 : Rat := ((821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G035082P00AtanH2 : Rat := ((135780860507908251017104350707578523124630562103011468650690435193454664677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G035082P00AtanH3 : Rat := ((16042248322084206093754303744202555617752151542615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G035082P00AtanH4 : Rat := ((13268297041415237333982527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P00AtanP1 : Rat := ((3320774927298176420601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082P00AtanP2 : Rat := ((11027546117772208891797723320056424457201201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082P00AtanP3 : Rat := ((36619998657522294614698106396556080610438703433089935432658341801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082P00AtanP4 : Rat := ((121606773379592916022110020467628611450073455220976111386814845658785090163386195842401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082P00AtanP5 : Rat := ((403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082P00AtanP6 : Rat := ((1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082P00AtanH6_exact : hsum (-q11EdgeS004G035082P00AtanDown ^ 2) 6 0 = q11EdgeS004G035082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge8 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (-3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P00AtanH5_exact : hsum (-q11EdgeS004G035082P00AtanDown ^ 2) 5 1 = q11EdgeS004G035082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge8 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (-3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3320774927298176420601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH6)) = q11EdgeS004G035082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P00AtanDown ^ 2) 5 0 q11EdgeS004G035082P00AtanH6 q11EdgeS004G035082P00AtanH5 q11EdgeS004G035082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b16a0f170c49f32 : q11EdgeS004G035082P00AtanH4 = N3.frac (13268297041415237333982527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanH4_exact : hsum (-q11EdgeS004G035082P00AtanDown ^ 2) 4 2 = q11EdgeS004G035082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge8 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (-3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P00AtanH4 = N3.frac (13268297041415237333982527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b16a0f170c49f32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3320774927298176420601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3320774927298176420601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH5) = N3.frac (-3320774927298176420601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3320774927298176420601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268297041415237333982527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH5)) = N3.frac (13268297041415237333982527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268297041415237333982527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268297041415237333982527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH5)) = q11EdgeS004G035082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P00AtanDown ^ 2) 4 1 q11EdgeS004G035082P00AtanH5 q11EdgeS004G035082P00AtanH4 q11EdgeS004G035082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4ac95dd5d540edf : q11EdgeS004G035082P00AtanH3 = N3.frac (16042248322084206093754303744202555617752151542615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanH3_exact : hsum (-q11EdgeS004G035082P00AtanDown ^ 2) 3 3 = q11EdgeS004G035082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge8 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (-3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P00AtanH3 = N3.frac (16042248322084206093754303744202555617752151542615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4ac95dd5d540edf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P00AtanH4 = N3.frac (13268297041415237333982527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b16a0f170c49f32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3320774927298176420601 : Int) * (13268297041415237333982527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4895669793675143783747059382365371209015204303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH4) = N3.frac (-4895669793675143783747059382365371209015204303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4895669793675143783747059382365371209015204303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16042248322084206093754303744202555617752151542615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH4)) = N3.frac (16042248322084206093754303744202555617752151542615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16042248322084206093754303744202555617752151542615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16042248322084206093754303744202555617752151542615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH4)) = q11EdgeS004G035082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P00AtanDown ^ 2) 3 2 q11EdgeS004G035082P00AtanH4 q11EdgeS004G035082P00AtanH3 q11EdgeS004G035082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d4e0990a90401d8d : q11EdgeS004G035082P00AtanH2 = N3.frac (135780860507908251017104350707578523124630562103011468650690435193454664677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanH2_exact : hsum (-q11EdgeS004G035082P00AtanDown ^ 2) 2 4 = q11EdgeS004G035082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge8 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (-3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P00AtanH2 = N3.frac (135780860507908251017104350707578523124630562103011468650690435193454664677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4e0990a90401d8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P00AtanH3 = N3.frac (16042248322084206093754303744202555617752151542615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4ac95dd5d540edf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3320774927298176420601 : Int) * (16042248322084206093754303744202555617752151542615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-53272696005468472161911369925240518817139591282238224934648461215411615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH3) = N3.frac (-53272696005468472161911369925240518817139591282238224934648461215411615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-53272696005468472161911369925240518817139591282238224934648461215411615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135780860507908251017104350707578523124630562103011468650690435193454664677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH3)) = N3.frac (135780860507908251017104350707578523124630562103011468650690435193454664677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135780860507908251017104350707578523124630562103011468650690435193454664677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135780860507908251017104350707578523124630562103011468650690435193454664677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH3)) = q11EdgeS004G035082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P00AtanDown ^ 2) 2 3 q11EdgeS004G035082P00AtanH3 q11EdgeS004G035082P00AtanH2 q11EdgeS004G035082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15d062487a04a61a : q11EdgeS004G035082P00AtanH1 = N3.frac (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanH1_exact : hsum (-q11EdgeS004G035082P00AtanDown ^ 2) 1 5 = q11EdgeS004G035082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge8 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (-3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P00AtanH1 = N3.frac (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15d062487a04a61a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P00AtanH2 = N3.frac (135780860507908251017104350707578523124630562103011468650690435193454664677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4e0990a90401d8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3320774927298176420601 : Int) * (135780860507908251017104350707578523124630562103011468650690435193454664677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-450897677181632856166394137114335861397652812439041123517025917194257642123865424475954569810877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH2) = N3.frac (-450897677181632856166394137114335861397652812439041123517025917194257642123865424475954569810877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-450897677181632856166394137114335861397652812439041123517025917194257642123865424475954569810877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH2)) = N3.frac (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH2)) = q11EdgeS004G035082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P00AtanDown ^ 2) 1 4 q11EdgeS004G035082P00AtanH2 q11EdgeS004G035082P00AtanH1 q11EdgeS004G035082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ac563defe5bb34c : q11EdgeS004G035082P00AtanH0 = N3.frac (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanH0_exact : hsum (-q11EdgeS004G035082P00AtanDown ^ 2) 0 6 = q11EdgeS004G035082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge8 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (-3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P00AtanH0 = N3.frac (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ac563defe5bb34c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P00AtanH1 = N3.frac (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15d062487a04a61a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3320774927298176420601 : Int) * (821002315798005483153584174463934556537848282669994193059059941259971821499175015485412539761149129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-908787968518585378964908108881844958601788672552031065151685803639337688479927884780513600027367884642302873922596268843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH1) = N3.frac (-908787968518585378964908108881844958601788672552031065151685803639337688479927884780513600027367884642302873922596268843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-908787968518585378964908108881844958601788672552031065151685803639337688479927884780513600027367884642302873922596268843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH1)) = N3.frac (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P00AtanDown ^ 2)) * q11EdgeS004G035082P00AtanH1)) = q11EdgeS004G035082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P00AtanDown ^ 2) 0 5 q11EdgeS004G035082P00AtanH1 q11EdgeS004G035082P00AtanH0 q11EdgeS004G035082P00AtanH1_exact hBridge33
theorem q11EdgeS004G035082P00AtanP0_exact : (q11EdgeS004G035082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_89de4fd17f11205b : q11EdgeS004G035082P00AtanP1 = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanP1_exact : (q11EdgeS004G035082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P00AtanP1 = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89de4fd17f11205b
  have hBridge2 : q11EdgeS004G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge10 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3320774927298176420601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00AtanP0 * (q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3320774927298176420601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3320774927298176420601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P00AtanP0 * (q11EdgeS004G035082P00AtanDown ^ 2)) = q11EdgeS004G035082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00AtanDown ^ 2) 0 q11EdgeS004G035082P00AtanP0 q11EdgeS004G035082P00AtanP1 q11EdgeS004G035082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee1cf8255ad8db8c : q11EdgeS004G035082P00AtanP2 = N3.frac (11027546117772208891797723320056424457201201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanP2_exact : (q11EdgeS004G035082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P00AtanP2 = N3.frac (11027546117772208891797723320056424457201201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee1cf8255ad8db8c
  have hBridge2 : q11EdgeS004G035082P00AtanP1 = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89de4fd17f11205b
  have hBridge3 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge10 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3320774927298176420601 : Int) * (3320774927298176420601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11027546117772208891797723320056424457201201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00AtanP1 * (q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (11027546117772208891797723320056424457201201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11027546117772208891797723320056424457201201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11027546117772208891797723320056424457201201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P00AtanP1 * (q11EdgeS004G035082P00AtanDown ^ 2)) = q11EdgeS004G035082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00AtanDown ^ 2) 1 q11EdgeS004G035082P00AtanP1 q11EdgeS004G035082P00AtanP2 q11EdgeS004G035082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3a345b8fb31db92 : q11EdgeS004G035082P00AtanP3 = N3.frac (36619998657522294614698106396556080610438703433089935432658341801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanP3_exact : (q11EdgeS004G035082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P00AtanP3 = N3.frac (36619998657522294614698106396556080610438703433089935432658341801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3a345b8fb31db92
  have hBridge2 : q11EdgeS004G035082P00AtanP2 = N3.frac (11027546117772208891797723320056424457201201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee1cf8255ad8db8c
  have hBridge3 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge10 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11027546117772208891797723320056424457201201 : Int) * (3320774927298176420601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36619998657522294614698106396556080610438703433089935432658341801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00AtanP2 * (q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (36619998657522294614698106396556080610438703433089935432658341801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36619998657522294614698106396556080610438703433089935432658341801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36619998657522294614698106396556080610438703433089935432658341801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P00AtanP2 * (q11EdgeS004G035082P00AtanDown ^ 2)) = q11EdgeS004G035082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00AtanDown ^ 2) 2 q11EdgeS004G035082P00AtanP2 q11EdgeS004G035082P00AtanP3 q11EdgeS004G035082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5256ca68c30a3cbd : q11EdgeS004G035082P00AtanP4 = N3.frac (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanP4_exact : (q11EdgeS004G035082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P00AtanP4 = N3.frac (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5256ca68c30a3cbd
  have hBridge2 : q11EdgeS004G035082P00AtanP3 = N3.frac (36619998657522294614698106396556080610438703433089935432658341801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3a345b8fb31db92
  have hBridge3 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge10 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36619998657522294614698106396556080610438703433089935432658341801 : Int) * (3320774927298176420601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00AtanP3 * (q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P00AtanP3 * (q11EdgeS004G035082P00AtanDown ^ 2)) = q11EdgeS004G035082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00AtanDown ^ 2) 3 q11EdgeS004G035082P00AtanP3 q11EdgeS004G035082P00AtanP4 q11EdgeS004G035082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_627115e842c04838 : q11EdgeS004G035082P00AtanP5 = N3.frac (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanP5_exact : (q11EdgeS004G035082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P00AtanP5 = N3.frac (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_627115e842c04838
  have hBridge2 : q11EdgeS004G035082P00AtanP4 = N3.frac (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5256ca68c30a3cbd
  have hBridge3 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge10 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121606773379592916022110020467628611450073455220976111386814845658785090163386195842401 : Int) * (3320774927298176420601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00AtanP4 * (q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P00AtanP4 * (q11EdgeS004G035082P00AtanDown ^ 2)) = q11EdgeS004G035082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00AtanDown ^ 2) 4 q11EdgeS004G035082P00AtanP4 q11EdgeS004G035082P00AtanP5 q11EdgeS004G035082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8de420c80949daf1 : q11EdgeS004G035082P00AtanP6 = N3.frac (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanP6_exact : (q11EdgeS004G035082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P00AtanP6 = N3.frac (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8de420c80949daf1
  have hBridge2 : q11EdgeS004G035082P00AtanP5 = N3.frac (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_627115e842c04838
  have hBridge3 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57626165301 : Int) * (-57626165301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3320774927298176420601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P00AtanDown ^ 2) = (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanDown) := pow_two q11EdgeS004G035082P00AtanDown
  have hBridge10 : (q11EdgeS004G035082P00AtanDown ^ 2) = N3.frac (3320774927298176420601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403828724028583481400203521162326657329681389958873422255609050241716653520872014546582434421628118085703001 : Int) * (3320774927298176420601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P00AtanP5 * (q11EdgeS004G035082P00AtanDown ^ 2)) = N3.frac (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P00AtanP5 * (q11EdgeS004G035082P00AtanDown ^ 2)) = q11EdgeS004G035082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P00AtanDown ^ 2) 5 q11EdgeS004G035082P00AtanP5 q11EdgeS004G035082P00AtanP6 q11EdgeS004G035082P00AtanP5_exact hBridge19
def q11EdgeS004G035082P00AtanSeries : QI := ⟨((-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781 : Rat) / (5005 * 2 ^ 520)), ((-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G035082P00AtanShifted : QI := ⟨((968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651 : Rat) / (477313995361328125 * 2 ^ 520)), ((968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G035082P00AtanPositive : QI := ⟨((1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G035082P00AtanValue : QI := ⟨((1077145362599 : Rat) / 1099511627776), ((1077145362601 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e367a5347c679eae : q11EdgeS004G035082P00AtanSeries.lo = N3.frac (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09d3dc91e1056076 : q11EdgeS004G035082P00AtanSeries.hi = N3.frac (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanSeries_exact : atser q11EdgeS004G035082P00AtanRatio = q11EdgeS004G035082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P00AtanRatio q11EdgeS004G035082P00AtanDown q11EdgeS004G035082P00AtanUp q11EdgeS004G035082P00AtanH0 q11EdgeS004G035082P00AtanP6 q11EdgeS004G035082P00AtanSeries
    q11EdgeS004G035082P00AtanDown_exact q11EdgeS004G035082P00AtanUp_exact q11EdgeS004G035082P00AtanH0_exact q11EdgeS004G035082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P00AtanDown = N3.frac (-57626165301) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P00AtanUp = N3.frac (-14406541325) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G035082P00AtanH0 = N3.frac (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ac563defe5bb34c
  have hBridge7 : q11EdgeS004G035082P00AtanP6 = N3.frac (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8de420c80949daf1
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57626165301 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57626165300 rfl
  have hBridge11 : q11EdgeS004G035082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-57626165301 : Int) * (993257415094941221638563973112277726658334941566699021374652166464509996788003932047632947412825697218180418335585188680917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-57237615988705055447022765590831435709033703692146773722650637996061621824872493642014867633385333915395440649447763373493797186261017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanH0) = N3.frac (-57237615988705055447022765590831435709033703692146773722650637996061621824872493642014867633385333915395440649447763373493797186261017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082P00AtanDown) = N3.frac (57626165301) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57626165301) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57626165301 : Int) * (1341024301676934659826878769069196206177225850445625899446809658803584710746754302678775943107696355330419648798986599990943923601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (77278088081093128206159919989268906484370894159389942593928657855298782432848734595400129601866281817585995155388767932362099644452741168901 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082P00AtanDown) * q11EdgeS004G035082P00AtanP6) = N3.frac (77278088081093128206159919989268906484370894159389942593928657855298782432848734595400129601866281817585995155388767932362099644452741168901) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (77278088081093128206159919989268906484370894159389942593928657855298782432848734595400129601866281817585995155388767932362099644452741168901 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (77278088081093128206159919989268906484370894159389942593928657855298782432848734595400129601866281817585995155388767932362099644452741168901 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082P00AtanDown) * q11EdgeS004G035082P00AtanP6) / (13 : Rat)) = N3.frac (77278088081093128206159919989268906484370894159389942593928657855298782432848734595400129601866281817585995155388767932362099644452741168901) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-57237615988705055447022765590831435709033703692146773722650637996061621824872493642014867633385333915395440649447763373493797186261017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (77278088081093128206159919989268906484370894159389942593928657855298782432848734595400129601866281817585995155388767932362099644452741168901 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanH0) - (((-q11EdgeS004G035082P00AtanDown) * q11EdgeS004G035082P00AtanP6) / (13 : Rat))) = N3.frac (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-57237615988705055447022765590831435709033703692146773722650637996061621824872493642014867633385333915395440649447763373493797186261017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (77278088081093128206159919989268906484370894159389942593928657855298782432848734595400129601866281817585995155388767932362099644452741168901 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-899548413685124583827185952302256097925179456902015317860883651967769583977761815584426628575576718044118829691569072997708466396001595346885989621589883206011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanH0) + (((-q11EdgeS004G035082P00AtanDown) * q11EdgeS004G035082P00AtanP6) / (13 : Rat))) = N3.frac (-899548413685124583827185952302256097925179456902015317860883651967769583977761815584426628575576718044118829691569072997708466396001595346885989621589883206011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-14406541325 : Int) * 1099511627776 - (-57626165301 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G035082P00AtanUp - q11EdgeS004G035082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-899548413685124583827185952302256097925179456902015317860883651967769583977761815584426628575576718044118829691569072997708466396001595346885989621589883206011 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanH0) + (((-q11EdgeS004G035082P00AtanDown) * q11EdgeS004G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P00AtanUp - q11EdgeS004G035082P00AtanDown)) = N3.frac (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082P00AtanSeries.lo = N3.frac (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e367a5347c679eae
  have hBridge53 : q11EdgeS004G035082P00AtanSeries.hi = N3.frac (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d3dc91e1056076
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanH0) - (((-q11EdgeS004G035082P00AtanDown) * q11EdgeS004G035082P00AtanP6) / (13 : Rat))) = q11EdgeS004G035082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082P00AtanDown * q11EdgeS004G035082P00AtanH0) + (((-q11EdgeS004G035082P00AtanDown) * q11EdgeS004G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P00AtanUp - q11EdgeS004G035082P00AtanDown)) = q11EdgeS004G035082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_970473879dbe5685 : q11EdgeS004G035082P00AtanShifted.lo = N3.frac (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b101ff6355292ac : q11EdgeS004G035082P00AtanShifted.hi = N3.frac (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanShifted_exact : atanS q11EdgeS004G035082P00AtanReduced = q11EdgeS004G035082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P00AtanReduced q11EdgeS004G035082P00AtanRatio q11EdgeS004G035082P00AtanIndex q11EdgeS004G035082P00AtanSeries q11EdgeS004G035082P00AtanShifted
    q11EdgeS004G035082P00AtanIndex_exact q11EdgeS004G035082P00AtanRatio_exact q11EdgeS004G035082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P00AtanSeries.lo = N3.frac (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e367a5347c679eae
  have hBridge9 : q11EdgeS004G035082P00AtanSeries.hi = N3.frac (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d3dc91e1056076
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-899548413685124643331313774743964816668317848639073310826472154698025381302828364164489101869102356502218623128606072538924736045352903265702715850200583259781 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G035082P00AtanSeries.lo) = N3.frac (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-899548413669500232332854411184191203790064659541743584156845471357719503394836830031633701646874585998286052375914139207445826248409878228611151753631900875131 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G035082P00AtanSeries.hi) = N3.frac (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P00AtanShifted.lo = N3.frac (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_970473879dbe5685
  have hBridge21 : q11EdgeS004G035082P00AtanShifted.hi = N3.frac (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b101ff6355292ac
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G035082P00AtanSeries.lo) = q11EdgeS004G035082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G035082P00AtanSeries.hi) = q11EdgeS004G035082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_924cef705410b2a0 : q11EdgeS004G035082P00AtanPositive.lo = N3.frac (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ab7478bc2938587 : q11EdgeS004G035082P00AtanPositive.hi = N3.frac (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P00AtanPositive_exact : atanP q11EdgeS004G035082P00AtanMagnitude = q11EdgeS004G035082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P00AtanMagnitude q11EdgeS004G035082P00AtanReduced q11EdgeS004G035082P00AtanShifted q11EdgeS004G035082P00AtanPositive
    q11EdgeS004G035082P00AtanReduced_exact q11EdgeS004G035082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P00AtanMagnitude = N3.frac (1575457806088979079) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (1 : Int) * 1057456019375000000 < (1575457806088979079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518001786713979078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082P00AtanShifted.lo = N3.frac (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_970473879dbe5685
  have hBridge24 : q11EdgeS004G035082P00AtanShifted.hi = N3.frac (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b101ff6355292ac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (968480836242133874248339015391829516248306855078354960702679858531982966694917539809082367503762681521250039894764185167217663144174121409342887266725550750405898716079369589 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P00AtanShifted.hi) = N3.frac (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (968480836240643814298880080636098843060097760473192253069104090520993348422612892464543943771130959569348673064563300981873959510274413053980046435775960707739371301204480651 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P00AtanShifted.lo) = N3.frac (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082P00AtanPositive.lo = N3.frac (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_924cef705410b2a0
  have hBridge46 : q11EdgeS004G035082P00AtanPositive.hi = N3.frac (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ab7478bc2938587
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P00AtanShifted.hi) = q11EdgeS004G035082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P00AtanShifted.lo) = q11EdgeS004G035082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082P00AtanValue_exact : atanI q11EdgeS004G035082P00AtanArgument = q11EdgeS004G035082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P00AtanArgument q11EdgeS004G035082P00AtanMagnitude q11EdgeS004G035082P00AtanPositive q11EdgeS004G035082P00AtanValue
    q11EdgeS004G035082P00AtanMagnitude_exact q11EdgeS004G035082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P00AtanArgument = N3.frac (1575457806088979079) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (1575457806088979079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1575457806088979079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P00AtanPositive.lo = N3.frac (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_924cef705410b2a0
  have hBridge10 : q11EdgeS004G035082P00AtanPositive.hi = N3.frac (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ab7478bc2938587
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1077145362599 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1040454110408038667851352552820066914116366356814182006945422140866434366457356776006782683038015815107303998754814562570925009966969882579540780238306142415890961025441202176 rfl
  have hInt13 : (1605005050253476895748657498815436978966074568691859101284851511098307828214493754925207182240669246421714051882775047545030027462462778080335309619787220821092425698603520651 : Int) * 1099511627776 < ((1077145362599 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 597877888843980338090248890442146461568062987230371920190965188865680598643182838712293998171099215546714786651029252969188226934245756643650147820176545584109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P00AtanPositive.lo) = N3.frac (1077145362599) 1099511627776 := root129_rdn_cert (1077145362599 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1077145362601 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1040460360676262722325643689364612850388901377751235347842016953820587678488794179435159129876524059706742277064823674660715313639082173140429627769373351286401430671016853503 rfl
  have hInt17 : (1605005050254966955706308093567427747183991670513332875796849425829520216122480338918406180798803666447210802119021506883643825023391705513398716635242889059874907753770823029 : Int) * 1099511627776 ≤ (1077145362601 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 597871638575756283615957753897600525295527966293318579294370375911527286611745435283917551332590970947276508341020140879397923262133466082761300289109336713598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G035082P00AtanPositive.hi) = N3.frac (1077145362601) 1099511627776 := root129_rup_cert (1077145362601 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P00AtanValue.lo = N3.frac (1077145362599) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G035082P00AtanValue.hi = N3.frac (1077145362601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077145362599 : Int) * 1099511627776 = (1077145362599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P00AtanPositive.lo) = q11EdgeS004G035082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1077145362601 : Int) * 1099511627776 = (1077145362601 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P00AtanPositive.hi) = q11EdgeS004G035082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P00 : EV := ⟨⟨((50381780207 : Rat) / 137438953472), ((403054241661 : Rat) / 1099511627776)⟩, ⟨((1292443600907 : Rat) / 2199023255552), ((646221800455 : Rat) / 1099511627776)⟩, ⟨((1077145362599 : Rat) / 1099511627776), ((1077145362601 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G035082P00AtU_exact : edge q11EdgeS004G035082P00U q11EdgeS004G035082Y = q11EdgeS004G035082P00 := by
  refine q11Edge082_exact q11EdgeS004G035082P00U q11EdgeS004G035082Y q11EdgeS004G035082P00LogArgument q11EdgeS004G035082P00AtanArgument q11EdgeS004G035082P00LogValue q11EdgeS004G035082P00AtanValue q11EdgeS004G035082P00
    q11EdgeS004G035082P00LogArgument_exact q11EdgeS004G035082P00AtanArgument_exact q11EdgeS004G035082P00LogValue_exact q11EdgeS004G035082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P00U = N3.frac (1575457806088979079) (1054187765894605000) := rfl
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
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (1575457806088979079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1575457806088979079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P00LogValue.lo = N3.frac (1292443600907) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082P00LogValue.hi = N3.frac (646221800455) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1292443600907 : Int) * (2199023255552 : Int) = (1292443600907 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.lo) = N3.frac (1292443600907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (646221800455 : Int) * (1099511627776 : Int) = (646221800455 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.hi) = N3.frac (646221800455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P00AtanValue.lo = N3.frac (1077145362599) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G035082P00AtanValue.hi = N3.frac (1077145362601) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1292443600907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-906579654645 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.lo) - (1 : Rat)) = N3.frac (-906579654645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (463636682584128784162619392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1575457806088979079 : Int) * (-906579654645 : Int) * (463636682584128784162619392000 : Int) = (-285655598750383206316090034391 : Int) * 1054187765894605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.lo) - (1 : Rat))) = N3.frac (-285655598750383206316090034391) (463636682584128784162619392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (1077145362599 : Int) * (28977292661508049010163712 : Int) = (28475846185554488608890625 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.lo) = N3.frac (28475846185554488608890625) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (463636682584128784162619392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (463636682584128784162619392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-285655598750383206316090034391 : Int) * 28977292661508049010163712 + (28475846185554488608890625 : Int) * 463636682584128784162619392000) * (463636682584128784162619392000 : Int) = (169957940218488611426159965609 : Int) * 463636682584128784162619392000 * 28977292661508049010163712 := rfl
  have hBridge57 : ((q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.lo)) = N3.frac (169957940218488611426159965609) (463636682584128784162619392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((646221800455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-453289827321 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.hi) - (1 : Rat)) = N3.frac (-453289827321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1575457806088979079 : Int) * (-453289827321 : Int) * (1159091706460321960406548480000 : Int) = (-714138996873594829081091617359 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.hi) - (1 : Rat))) = N3.frac (-714138996873594829081091617359) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (1077145362601 : Int) * (28977292661508049010163712 : Int) = (28475846185607361409859375 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.hi) = N3.frac (28475846185607361409859375) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-714138996873594829081091617359 : Int) * 28977292661508049010163712 + (28475846185607361409859375 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (424894850550699627313283382641 : Int) * 1159091706460321960406548480000 * 28977292661508049010163712 := rfl
  have hBridge77 : ((q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.hi)) = N3.frac (424894850550699627313283382641) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (463636682584128784162619392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (403054241656 : Int) * 463636682584128784162619392000 ≤ (169957940218488611426159965609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236900717589234590595976003584 rfl
  have hInt80 : (169957940218488611426159965609 : Int) * 1099511627776 < ((403054241656 : Int)+1) * 463636682584128784162619392000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226735964994894193566643388415 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.lo))) = N3.frac (403054241656) 1099511627776 := root129_rdn_cert (403054241656 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((403054241661 : Int)-1) * 1159091706460321960406548480000 < (424894850550699627313283382641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879606611758818650351695036415 rfl
  have hInt84 : (424894850550699627313283382641 : Int) * 1099511627776 ≤ (403054241661 : Int) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279485094701503310054853443584 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.hi))) = N3.frac (403054241661) 1099511627776 := root129_rup_cert (403054241661 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P00.g.lo = N3.frac (50381780207) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (403054241656 : Int) * 137438953472 = (50381780207 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.lo))) = q11EdgeS004G035082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P00.g.hi = N3.frac (403054241661) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (403054241661 : Int) * 1099511627776 = (403054241661 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P00AtanValue.hi))) = q11EdgeS004G035082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P00.l.lo = N3.frac (1292443600907) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1292443600907 : Int) * 2199023255552 = (1292443600907 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.lo) = q11EdgeS004G035082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P00.l.hi = N3.frac (646221800455) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (646221800455 : Int) * 1099511627776 = (646221800455 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P00LogValue.hi) = q11EdgeS004G035082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P00.a.lo = N3.frac (1077145362599) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1077145362599 : Int) * 1099511627776 = (1077145362599 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G035082P00AtanValue.lo = q11EdgeS004G035082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P00.a.hi = N3.frac (1077145362601) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1077145362601 : Int) * 1099511627776 = (1077145362601 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G035082P00AtanValue.hi = q11EdgeS004G035082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P00_exact : edge (q11EdgeS004G035082X - pinnedEdge 0) q11EdgeS004G035082Y = q11EdgeS004G035082P00 := by
  rw [q11EdgeS004G035082P00U_exact]
  exact q11EdgeS004G035082P00AtU_exact

end Li2Lean.P0.Q11Data
end
