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
def q11EdgeS004G035082E2U : Rat := ((-269370784226579671 : Rat) / 1054187765894605000)
def q11EdgeS004G035082E2LogArgument : Rat := ((1190773852307262918673427475310468241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082E2AtanArgument : Rat := ((-269370784226579671 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082E2U_exact : q11EdgeS004G035082X - 2 = q11EdgeS004G035082E2U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 1 - (2 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (-269370784226579671 : Int) * 1054187765894605000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082X - (2 : Rat)) = N3.frac (-269370784226579671) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082E2U = N3.frac (-269370784226579671) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-269370784226579671 : Int) * 1054187765894605000 = (-269370784226579671 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X - (2 : Rat)) = q11EdgeS004G035082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082E2LogArgument_exact : q11EdgeS004G035082E2U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082E2LogArgument := by
  have hBridge1 : q11EdgeS004G035082E2U = N3.frac (-269370784226579671) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269370784226579671 : Int) * (-269370784226579671 : Int) * (1111311845761858516815968106025000000 : Int) = (72560619394842543282802475310468241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082E2U * q11EdgeS004G035082E2U) = N3.frac (72560619394842543282802475310468241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2U ^ 2) = (q11EdgeS004G035082E2U * q11EdgeS004G035082E2U) := pow_two q11EdgeS004G035082E2U
  have hBridge8 : (q11EdgeS004G035082E2U ^ 2) = N3.frac (72560619394842543282802475310468241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((72560619394842543282802475310468241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (1190773852307262918673427475310468241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082E2U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082E2LogArgument = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1190773852307262918673427475310468241 : Int) * 1111311845761858516815968106025000000 = (1190773852307262918673427475310468241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082E2U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082E2AtanArgument_exact : q11EdgeS004G035082E2U / q11EdgeS004G035082Y = q11EdgeS004G035082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G035082E2U = N3.frac (-269370784226579671) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-269370784226579671 : Int) * 210837553178921 * (1057456019375000000 : Int) = (-269370784226579671 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082E2U / q11EdgeS004G035082Y) = N3.frac (-269370784226579671) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082E2AtanArgument = N3.frac (-269370784226579671) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-269370784226579671 : Int) * 1057456019375000000 = (-269370784226579671 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082E2U / q11EdgeS004G035082Y) = q11EdgeS004G035082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082E2LogK : Int := 0
def q11EdgeS004G035082E2LogDown : Rat := ((1178129884655 : Rat) / 1099511627776)
def q11EdgeS004G035082E2LogUp : Rat := ((73633117791 : Rat) / 68719476736)
def q11EdgeS004G035082E2LogY : Rat := ((78618256879 : Rat) / 2277641512431)
theorem q11EdgeS004G035082E2LogK_exact : logRed q11EdgeS004G035082E2LogArgument = q11EdgeS004G035082E2LogK := by
  have hBridge1 : q11EdgeS004G035082E2LogArgument = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22889267490387291177941009931634639 : Int) * 1190773852307262918673427475310468241 + (24525916222313452140439674101798865 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082E2LogArgument.num = (1190773852307262918673427475310468241 : Int) ∧ q11EdgeS004G035082E2LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (-22889267490387291177941009931634639) (24525916222313452140439674101798865) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 1190773852307262918673427475310468241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1190773852307262918673427475310468241 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1190773852307262918673427475310468241 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1190773852307262918673427475310468241 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (1190773852307262918673427475310468241 : Int) * 1111311845761858516815968106025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082E2LogArgument / pow2z (0 : Int)) = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1190773852307262918673427475310468241 : Int) * 3 ≤ (4 : Int) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 872925826125645311243589998168595277 rfl
  have hBridge42 : (q11EdgeS004G035082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt45 : (2 : Int) * 1111311845761858516815968106025000000 ≤ (1190773852307262918673427475310468241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1349697865398071722388346213881404723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (119 : Int) - 119 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G035082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1190773852307262918673427475310468241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G035082E2LogDown_exact : rdn (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK) = q11EdgeS004G035082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G035082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G035082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogArgument = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1190773852307262918673427475310468241 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (1190773852307262918673427475310468241 : Int) * 1111311845761858516815968106025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK) = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111311845761858516815968106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1178129884655 : Int) * 1111311845761858516815968106025000000 ≤ (1190773852307262918673427475310468241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303340002999067322302926088286462016 rfl
  have hInt18 : (1190773852307262918673427475310468241 : Int) * 1099511627776 < ((1178129884655 : Int)+1) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 807971842762791194513042017738537983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK)) = N3.frac (1178129884655) 1099511627776 := root129_rdn_cert (1178129884655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082E2LogDown = N3.frac (1178129884655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1178129884655 : Int) * 1099511627776 = (1178129884655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK)) = q11EdgeS004G035082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082E2LogUp_exact : rup (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK) = q11EdgeS004G035082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G035082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G035082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogArgument = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1190773852307262918673427475310468241 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (1190773852307262918673427475310468241 : Int) * 1111311845761858516815968106025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK) = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111311845761858516815968106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1178129884656 : Int)-1) * 1111311845761858516815968106025000000 < (1190773852307262918673427475310468241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303340002999067322302926088286462015 rfl
  have hInt18 : (1190773852307262918673427475310468241 : Int) * 1099511627776 ≤ (1178129884656 : Int) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 807971842762791194513042017738537984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK)) = N3.frac (1178129884656) 1099511627776 := root129_rup_cert (1178129884656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082E2LogUp = N3.frac (73633117791) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1178129884656 : Int) * 68719476736 = (73633117791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082E2LogArgument / pow2z q11EdgeS004G035082E2LogK)) = q11EdgeS004G035082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082E2LogY_exact : logCoordinate q11EdgeS004G035082E2LogDown = q11EdgeS004G035082E2LogY := by
  have hBridge1 : q11EdgeS004G035082E2LogDown = N3.frac (1178129884655) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1178129884655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (78618256879 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082E2LogDown - (1 : Rat)) = N3.frac (78618256879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1178129884655 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2277641512431 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082E2LogDown + (1 : Rat)) = N3.frac (2277641512431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78618256879 : Int) * 1099511627776 * (2277641512431 : Int) = (78618256879 : Int) * 1099511627776 * (2277641512431 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082E2LogDown - (1 : Rat)) / (q11EdgeS004G035082E2LogDown + (1 : Rat))) = N3.frac (78618256879) (2277641512431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082E2LogDown = ((q11EdgeS004G035082E2LogDown - (1 : Rat)) / (q11EdgeS004G035082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082E2LogDown = N3.frac (78618256879) (2277641512431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt23 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78618256879 : Int) * 2277641512431 = (78618256879 : Int) * 2277641512431 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082E2LogDown = q11EdgeS004G035082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082E2LogH0 : Rat := ((1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932 : Rat) / 1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385)
def q11EdgeS004G035082E2LogH1 : Rat := ((93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667 : Rat) / 278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785)
def q11EdgeS004G035082E2LogH2 : Rat := ((10759020351132343302309214732622419195667971679609887118789706185521762052192 : Rat) / 53749316709884622371422207143068660105197521889036565033715144111429749161185)
def q11EdgeS004G035082E2LogH3 : Rat := ((296303528464508483767632079614393830332341363439351 : Rat) / 2072202550605039085080351765195965525475437435218317)
def q11EdgeS004G035082E2LogH4 : Rat := ((6346642991496770697801460 : Rat) / 57064159450638704402827371)
def q11EdgeS004G035082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082E2LogP1 : Rat := ((6180830314692430820641 : Rat) / 5187650859148973127529761)
def q11EdgeS004G035082E2LogP2 : Rat := ((38202663379020933409611039863921568711650881 : Rat) / 26911721436429079027017555392155396434745940717121)
def q11EdgeS004G035082E2LogP3 : Rat := ((236124179915042958412906637083923653340994267061075122628720634721 : Rat) / 139608614830869149016681057514464052221292264646848220866792582107609738081)
def q11EdgeS004G035082E2LogP4 : Rat := ((1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161 : Rat) / 724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641)
def q11EdgeS004G035082E2LogP5 : Rat := ((9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201 : Rat) / 3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801)
def q11EdgeS004G035082E2LogP6 : Rat := ((55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841 : Rat) / 19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561)
theorem q11EdgeS004G035082E2LogH6_exact : hsum (q11EdgeS004G035082E2LogY ^ 2) 6 0 = q11EdgeS004G035082E2LogH6 := by
  have hBridge1 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt2 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge6 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge8 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082E2LogH5_exact : hsum (q11EdgeS004G035082E2LogY ^ 2) 5 1 = q11EdgeS004G035082E2LogH5 := by
  have hBridge1 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt2 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge6 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge8 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6180830314692430820641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5187650859148973127529761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH6)) = q11EdgeS004G035082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 5 0 q11EdgeS004G035082E2LogH6 q11EdgeS004G035082E2LogH5 q11EdgeS004G035082E2LogH6_exact hBridge32
theorem q11EdgeS004G035082E2LogH4_exact : hsum (q11EdgeS004G035082E2LogY ^ 2) 4 2 = q11EdgeS004G035082E2LogH4 := by
  have hBridge1 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt2 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge6 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge8 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogH4 = N3.frac (6346642991496770697801460) (57064159450638704402827371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57064159450638704402827371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6180830314692430820641 : Int) * (1 : Int) * (57064159450638704402827371 : Int) = (6180830314692430820641 : Int) * 5187650859148973127529761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH5) = N3.frac (6180830314692430820641) (57064159450638704402827371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57064159450638704402827371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57064159450638704402827371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57064159450638704402827371 + (6180830314692430820641 : Int) * 9) * (57064159450638704402827371 : Int) = (6346642991496770697801460 : Int) * 9 * 57064159450638704402827371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH5)) = N3.frac (6346642991496770697801460) (57064159450638704402827371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57064159450638704402827371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57064159450638704402827371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6346642991496770697801460 : Int) * 57064159450638704402827371 = (6346642991496770697801460 : Int) * 57064159450638704402827371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH5)) = q11EdgeS004G035082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 4 1 q11EdgeS004G035082E2LogH5 q11EdgeS004G035082E2LogH4 q11EdgeS004G035082E2LogH5_exact hBridge32
theorem q11EdgeS004G035082E2LogH3_exact : hsum (q11EdgeS004G035082E2LogY ^ 2) 3 3 = q11EdgeS004G035082E2LogH3 := by
  have hBridge1 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt2 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge6 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge8 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogH3 = N3.frac (296303528464508483767632079614393830332341363439351) (2072202550605039085080351765195965525475437435218317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E2LogH4 = N3.frac (6346642991496770697801460) (57064159450638704402827371) := rfl
  have hInt19 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57064159450638704402827371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296028935800719869297193109313709360782205347888331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6180830314692430820641 : Int) * (6346642991496770697801460 : Int) * (296028935800719869297193109313709360782205347888331 : Int) = (39227523398373495776995757240638507162287935860 : Int) * 5187650859148973127529761 * 57064159450638704402827371 := rfl
  have hBridge23 : ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH4) = N3.frac (39227523398373495776995757240638507162287935860) (296028935800719869297193109313709360782205347888331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296028935800719869297193109313709360782205347888331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2072202550605039085080351765195965525475437435218317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296028935800719869297193109313709360782205347888331 + (39227523398373495776995757240638507162287935860 : Int) * 7) * (2072202550605039085080351765195965525475437435218317 : Int) = (296303528464508483767632079614393830332341363439351 : Int) * 7 * 296028935800719869297193109313709360782205347888331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH4)) = N3.frac (296303528464508483767632079614393830332341363439351) (2072202550605039085080351765195965525475437435218317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2072202550605039085080351765195965525475437435218317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2072202550605039085080351765195965525475437435218317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296303528464508483767632079614393830332341363439351 : Int) * 2072202550605039085080351765195965525475437435218317 = (296303528464508483767632079614393830332341363439351 : Int) * 2072202550605039085080351765195965525475437435218317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH4)) = q11EdgeS004G035082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 3 2 q11EdgeS004G035082E2LogH4 q11EdgeS004G035082E2LogH3 q11EdgeS004G035082E2LogH4_exact hBridge32
theorem q11EdgeS004G035082E2LogH2_exact : hsum (q11EdgeS004G035082E2LogY ^ 2) 2 4 = q11EdgeS004G035082E2LogH2 := by
  have hBridge1 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt2 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge6 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge8 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogH2 = N3.frac (10759020351132343302309214732622419195667971679609887118789706185521762052192) (53749316709884622371422207143068660105197521889036565033715144111429749161185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E2LogH3 = N3.frac (296303528464508483767632079614393830332341363439351) (2072202550605039085080351765195965525475437435218317) := rfl
  have hInt19 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2072202550605039085080351765195965525475437435218317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10749863341976924474284441428613732021039504377807313006743028822285949832237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6180830314692430820641 : Int) * (296303528464508483767632079614393830332341363439351 : Int) * (10749863341976924474284441428613732021039504377807313006743028822285949832237 : Int) = (1831401831083765604954660801737434925693460360514822409335472647162443991 : Int) * 5187650859148973127529761 * 2072202550605039085080351765195965525475437435218317 := rfl
  have hBridge23 : ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH3) = N3.frac (1831401831083765604954660801737434925693460360514822409335472647162443991) (10749863341976924474284441428613732021039504377807313006743028822285949832237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10749863341976924474284441428613732021039504377807313006743028822285949832237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53749316709884622371422207143068660105197521889036565033715144111429749161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10749863341976924474284441428613732021039504377807313006743028822285949832237 + (1831401831083765604954660801737434925693460360514822409335472647162443991 : Int) * 5) * (53749316709884622371422207143068660105197521889036565033715144111429749161185 : Int) = (10759020351132343302309214732622419195667971679609887118789706185521762052192 : Int) * 5 * 10749863341976924474284441428613732021039504377807313006743028822285949832237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH3)) = N3.frac (10759020351132343302309214732622419195667971679609887118789706185521762052192) (53749316709884622371422207143068660105197521889036565033715144111429749161185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53749316709884622371422207143068660105197521889036565033715144111429749161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53749316709884622371422207143068660105197521889036565033715144111429749161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10759020351132343302309214732622419195667971679609887118789706185521762052192 : Int) * 53749316709884622371422207143068660105197521889036565033715144111429749161185 = (10759020351132343302309214732622419195667971679609887118789706185521762052192 : Int) * 53749316709884622371422207143068660105197521889036565033715144111429749161185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH3)) = q11EdgeS004G035082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 2 3 q11EdgeS004G035082E2LogH3 q11EdgeS004G035082E2LogH2 q11EdgeS004G035082E2LogH3_exact hBridge32
theorem q11EdgeS004G035082E2LogH1_exact : hsum (q11EdgeS004G035082E2LogY ^ 2) 1 5 = q11EdgeS004G035082E2LogH1 := by
  have hBridge1 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt2 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge6 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge8 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogH1 = N3.frac (93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667) (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E2LogH2 = N3.frac (10759020351132343302309214732622419195667971679609887118789706185521762052192) (53749316709884622371422207143068660105197521889036565033715144111429749161185) := rfl
  have hInt19 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53749316709884622371422207143068660105197521889036565033715144111429749161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6180830314692430820641 : Int) * (10759020351132343302309214732622419195667971679609887118789706185521762052192 : Int) * (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) = (66499679142671588999795449067343362788246125953877370780205756247027146103627271238851638832895072 : Int) * 5187650859148973127529761 * 53749316709884622371422207143068660105197521889036565033715144111429749161185 := rfl
  have hBridge23 : ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH2) = N3.frac (66499679142671588999795449067343362788246125953877370780205756247027146103627271238851638832895072) (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 + (66499679142671588999795449067343362788246125953877370780205756247027146103627271238851638832895072 : Int) * 3) * (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) = (93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667 : Int) * 3 * 278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH2)) = N3.frac (93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667) (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667 : Int) * 278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 = (93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667 : Int) * 278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH2)) = q11EdgeS004G035082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 1 4 q11EdgeS004G035082E2LogH2 q11EdgeS004G035082E2LogH1 q11EdgeS004G035082E2LogH2_exact hBridge32
theorem q11EdgeS004G035082E2LogH0_exact : hsum (q11EdgeS004G035082E2LogY ^ 2) 0 6 = q11EdgeS004G035082E2LogH0 := by
  have hBridge1 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt2 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge6 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge8 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082E2LogH0 = N3.frac (1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932) (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082E2LogH1 = N3.frac (93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667) (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785) := rfl
  have hInt19 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6180830314692430820641 : Int) * (93010729348710411205285857352682736548841122573361363875450872361192572188949357051538015579124070667 : Int) * (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) = (574883535550162282036381597646877895409262323002649269398771551221925267040031439997183664029640109804333322557907286237547 : Int) * 5187650859148973127529761 * 278832689008703218848858185710846179558158629342222459514011999814836635128537189340897491820873526785 := rfl
  have hBridge23 : ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH1) = N3.frac (574883535550162282036381597646877895409262323002649269398771551221925267040031439997183664029640109804333322557907286237547) (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 + (574883535550162282036381597646877895409262323002649269398771551221925267040031439997183664029640109804333322557907286237547 : Int) * 1) * (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) = (1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932 : Int) * 1 * 1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH1)) = N3.frac (1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932) (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932 : Int) * 1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 = (1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932 : Int) * 1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082E2LogY ^ 2) * q11EdgeS004G035082E2LogH1)) = q11EdgeS004G035082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 0 5 q11EdgeS004G035082E2LogH1 q11EdgeS004G035082E2LogH0 q11EdgeS004G035082E2LogH1_exact hBridge32
theorem q11EdgeS004G035082E2LogP0_exact : (q11EdgeS004G035082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082E2LogP0 := by
  have hBridge1 : q11EdgeS004G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082E2LogP1_exact : (q11EdgeS004G035082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082E2LogP1 := by
  have hBridge1 : q11EdgeS004G035082E2LogP1 = N3.frac (6180830314692430820641) (5187650859148973127529761) := rfl
  have hBridge2 : q11EdgeS004G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt4 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge8 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge10 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6180830314692430820641 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 1 * 5187650859148973127529761 := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogP0 * (q11EdgeS004G035082E2LogY ^ 2)) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6180830314692430820641 : Int) * 5187650859148973127529761 = (6180830314692430820641 : Int) * 5187650859148973127529761 := rfl
  have hBridge19 : (q11EdgeS004G035082E2LogP0 * (q11EdgeS004G035082E2LogY ^ 2)) = q11EdgeS004G035082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 0 q11EdgeS004G035082E2LogP0 q11EdgeS004G035082E2LogP1 q11EdgeS004G035082E2LogP0_exact hBridge19
theorem q11EdgeS004G035082E2LogP2_exact : (q11EdgeS004G035082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082E2LogP2 := by
  have hBridge1 : q11EdgeS004G035082E2LogP2 = N3.frac (38202663379020933409611039863921568711650881) (26911721436429079027017555392155396434745940717121) := rfl
  have hBridge2 : q11EdgeS004G035082E2LogP1 = N3.frac (6180830314692430820641) (5187650859148973127529761) := rfl
  have hBridge3 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt4 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge8 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge10 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge9.trans hBridge8
  have hInt11 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26911721436429079027017555392155396434745940717121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6180830314692430820641 : Int) * (6180830314692430820641 : Int) * (26911721436429079027017555392155396434745940717121 : Int) = (38202663379020933409611039863921568711650881 : Int) * 5187650859148973127529761 * 5187650859148973127529761 := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogP1 * (q11EdgeS004G035082E2LogY ^ 2)) = N3.frac (38202663379020933409611039863921568711650881) (26911721436429079027017555392155396434745940717121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26911721436429079027017555392155396434745940717121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26911721436429079027017555392155396434745940717121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38202663379020933409611039863921568711650881 : Int) * 26911721436429079027017555392155396434745940717121 = (38202663379020933409611039863921568711650881 : Int) * 26911721436429079027017555392155396434745940717121 := rfl
  have hBridge19 : (q11EdgeS004G035082E2LogP1 * (q11EdgeS004G035082E2LogY ^ 2)) = q11EdgeS004G035082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 1 q11EdgeS004G035082E2LogP1 q11EdgeS004G035082E2LogP2 q11EdgeS004G035082E2LogP1_exact hBridge19
theorem q11EdgeS004G035082E2LogP3_exact : (q11EdgeS004G035082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082E2LogP3 := by
  have hBridge1 : q11EdgeS004G035082E2LogP3 = N3.frac (236124179915042958412906637083923653340994267061075122628720634721) (139608614830869149016681057514464052221292264646848220866792582107609738081) := rfl
  have hBridge2 : q11EdgeS004G035082E2LogP2 = N3.frac (38202663379020933409611039863921568711650881) (26911721436429079027017555392155396434745940717121) := rfl
  have hBridge3 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt4 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge8 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge10 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge9.trans hBridge8
  have hInt11 : (26911721436429079027017555392155396434745940717121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139608614830869149016681057514464052221292264646848220866792582107609738081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38202663379020933409611039863921568711650881 : Int) * (6180830314692430820641 : Int) * (139608614830869149016681057514464052221292264646848220866792582107609738081 : Int) = (236124179915042958412906637083923653340994267061075122628720634721 : Int) * 26911721436429079027017555392155396434745940717121 * 5187650859148973127529761 := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogP2 * (q11EdgeS004G035082E2LogY ^ 2)) = N3.frac (236124179915042958412906637083923653340994267061075122628720634721) (139608614830869149016681057514464052221292264646848220866792582107609738081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139608614830869149016681057514464052221292264646848220866792582107609738081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139608614830869149016681057514464052221292264646848220866792582107609738081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236124179915042958412906637083923653340994267061075122628720634721 : Int) * 139608614830869149016681057514464052221292264646848220866792582107609738081 = (236124179915042958412906637083923653340994267061075122628720634721 : Int) * 139608614830869149016681057514464052221292264646848220866792582107609738081 := rfl
  have hBridge19 : (q11EdgeS004G035082E2LogP2 * (q11EdgeS004G035082E2LogY ^ 2)) = q11EdgeS004G035082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 2 q11EdgeS004G035082E2LogP2 q11EdgeS004G035082E2LogP3 q11EdgeS004G035082E2LogP2_exact hBridge19
theorem q11EdgeS004G035082E2LogP4_exact : (q11EdgeS004G035082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082E2LogP4 := by
  have hBridge1 : q11EdgeS004G035082E2LogP4 = N3.frac (1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161) (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641) := rfl
  have hBridge2 : q11EdgeS004G035082E2LogP3 = N3.frac (236124179915042958412906637083923653340994267061075122628720634721) (139608614830869149016681057514464052221292264646848220866792582107609738081) := rfl
  have hBridge3 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt4 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge8 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge10 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge9.trans hBridge8
  have hInt11 : (139608614830869149016681057514464052221292264646848220866792582107609738081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236124179915042958412906637083923653340994267061075122628720634721 : Int) * (6180830314692430820641 : Int) * (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 : Int) = (1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161 : Int) * 139608614830869149016681057514464052221292264646848220866792582107609738081 * 5187650859148973127529761 := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogP3 * (q11EdgeS004G035082E2LogY ^ 2)) = N3.frac (1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161) (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161 : Int) * 724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 = (1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161 : Int) * 724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 := rfl
  have hBridge19 : (q11EdgeS004G035082E2LogP3 * (q11EdgeS004G035082E2LogY ^ 2)) = q11EdgeS004G035082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 3 q11EdgeS004G035082E2LogP3 q11EdgeS004G035082E2LogP4 q11EdgeS004G035082E2LogP3_exact hBridge19
theorem q11EdgeS004G035082E2LogP5_exact : (q11EdgeS004G035082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082E2LogP5 := by
  have hBridge1 : q11EdgeS004G035082E2LogP5 = N3.frac (9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201) (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801) := rfl
  have hBridge2 : q11EdgeS004G035082E2LogP4 = N3.frac (1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161) (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641) := rfl
  have hBridge3 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt4 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge8 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge10 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge9.trans hBridge8
  have hInt11 : (724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1459443489250787121642490996694729256273781563222400269122840428550432470649792428076161 : Int) * (6180830314692430820641 : Int) * (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 : Int) = (9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201 : Int) * 724240750671956412594436846002197868982230206083694700036394804713861389944252439846486991742528641 * 5187650859148973127529761 := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogP4 * (q11EdgeS004G035082E2LogY ^ 2)) = N3.frac (9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201) (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201 : Int) * 3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 = (9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201 : Int) * 3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 := rfl
  have hBridge19 : (q11EdgeS004G035082E2LogP4 * (q11EdgeS004G035082E2LogY ^ 2)) = q11EdgeS004G035082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 4 q11EdgeS004G035082E2LogP4 q11EdgeS004G035082E2LogP5 q11EdgeS004G035082E2LogP4_exact hBridge19
theorem q11EdgeS004G035082E2LogP6_exact : (q11EdgeS004G035082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082E2LogP6 := by
  have hBridge1 : q11EdgeS004G035082E2LogP6 = N3.frac (55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841) (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561) := rfl
  have hBridge2 : q11EdgeS004G035082E2LogP5 = N3.frac (9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201) (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801) := rfl
  have hBridge3 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hInt4 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge8 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge10 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge9.trans hBridge8
  have hInt11 : (3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9020572560941761842749800811736960723856449166860285272830672753311771743580220398968289527033638130078839201 : Int) * (6180830314692430820641 : Int) * (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 : Int) = (55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841 : Int) * 3757108152454071920718191925093174231759042307715815323041588519319853224601993951327055636285022295225975084769344122384801 * 5187650859148973127529761 := rfl
  have hBridge15 : (q11EdgeS004G035082E2LogP5 * (q11EdgeS004G035082E2LogY ^ 2)) = N3.frac (55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841) (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841 : Int) * 19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 = (55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841 : Int) * 19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 := rfl
  have hBridge19 : (q11EdgeS004G035082E2LogP5 * (q11EdgeS004G035082E2LogY ^ 2)) = q11EdgeS004G035082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2LogY ^ 2) 5 q11EdgeS004G035082E2LogP5 q11EdgeS004G035082E2LogP6 q11EdgeS004G035082E2LogP5_exact hBridge19
def q11EdgeS004G035082E2LogPositive : QI := ⟨((75934726357 : Rat) / 1099511627776), ((75934726359 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082E2LogPositive_exact : logPos q11EdgeS004G035082E2LogArgument q11EdgeS004G035082E2LogK = q11EdgeS004G035082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082E2LogArgument q11EdgeS004G035082E2LogK q11EdgeS004G035082E2LogDown q11EdgeS004G035082E2LogUp q11EdgeS004G035082E2LogY q11EdgeS004G035082E2LogH0 q11EdgeS004G035082E2LogP6 q11EdgeS004G035082E2LogPositive
    q11EdgeS004G035082E2LogDown_exact q11EdgeS004G035082E2LogUp_exact q11EdgeS004G035082E2LogY_exact q11EdgeS004G035082E2LogH0_exact q11EdgeS004G035082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E2LogDown = N3.frac (1178129884655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082E2LogUp = N3.frac (73633117791) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G035082E2LogY = N3.frac (78618256879) (2277641512431) := rfl
  have hBridge7 : q11EdgeS004G035082E2LogH0 = N3.frac (1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932) (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385) := rfl
  have hBridge8 : q11EdgeS004G035082E2LogP6 = N3.frac (55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841) (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1178129884655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1178129884654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2277641512431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277641512430 rfl
  have hInt15 : (0 : Int) * 2277641512431 ≤ (78618256879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78618256879 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G035082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78618256879 : Int) * (1447061522230367851758540272758518957122640550793591548640410351489365416738807702700913603633763223771804740958755394404385932 : Int) * (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 : Int) = (113765454474423828784216311045795969306658941529072627678015204213361610569870470419124287798464784963954904402125484341410972406229826228 : Int) * 2277641512431 * 1446486638694817689476503891160872079227231288470588899371011579938143491471767671260916419969733583662000407636197487118148385 := rfl
  have hBridge21 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0) = N3.frac (113765454474423828784216311045795969306658941529072627678015204213361610569870470419124287798464784963954904402125484341410972406229826228) (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (113765454474423828784216311045795969306658941529072627678015204213361610569870470419124287798464784963954904402125484341410972406229826228 : Int) * (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 : Int) = (227530908948847657568432622091591938613317883058145255356030408426723221139740940838248575596929569927909808804250968682821944812459652456 : Int) * 1 * 3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) = N3.frac (227530908948847657568432622091591938613317883058145255356030408426723221139740940838248575596929569927909808804250968682821944812459652456) (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (44392520707730902649486025636101050023267228823954281279733175607486058739397946823442634584212222135192427008411791749735364152444029866371241438195111325695791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78618256879 : Int) * (55754628340551576447261061111229238808349635653581201899888950815540752001381050191677305667691494199037552348294658447977110747841 : Int) * (44392520707730902649486025636101050023267228823954281279733175607486058739397946823442634584212222135192427008411791749735364152444029866371241438195111325695791 : Int) = (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239 : Int) * 2277641512431 * 19490565334993977309500153427000975690080330912729544005758682422980033310480667278348001494997441674152508003134806229499501090727286013861421562561 := rfl
  have hBridge31 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) = N3.frac (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239) (44392520707730902649486025636101050023267228823954281279733175607486058739397946823442634584212222135192427008411791749735364152444029866371241438195111325695791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2277641512431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (78618256879 : Int) * (78618256879 : Int) * (5187650859148973127529761 : Int) = (6180830314692430820641 : Int) * 2277641512431 * 2277641512431 := rfl
  have hBridge36 : (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) = N3.frac (6180830314692430820641) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G035082E2LogY ^ 2) = (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogY) := pow_two q11EdgeS004G035082E2LogY
  have hBridge38 : (q11EdgeS004G035082E2LogY ^ 2) = N3.frac (6180830314692430820641) (5187650859148973127529761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5187650859148973127529761 - (6180830314692430820641 : Int) * 1) * (5187650859148973127529761 : Int) = (5181470028834280696709120 : Int) * 1 * 5187650859148973127529761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2)) = N3.frac (5181470028834280696709120) (5187650859148973127529761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (44392520707730902649486025636101050023267228823954281279733175607486058739397946823442634584212222135192427008411791749735364152444029866371241438195111325695791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5187650859148973127529761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (44339629207283826160032331639537675905849498413411035850007636940984031970165208097600696883775089366333054426981100566929956269766505443559280395219897124126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5181470028834280696709120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239 : Int) * 5187650859148973127529761 * (44339629207283826160032331639537675905849498413411035850007636940984031970165208097600696883775089366333054426981100566929956269766505443559280395219897124126720 : Int) = (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239 : Int) * 44392520707730902649486025636101050023267228823954281279733175607486058739397946823442634584212222135192427008411791749735364152444029866371241438195111325695791 * (5181470028834280696709120 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))) = N3.frac (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239) (44339629207283826160032331639537675905849498413411035850007636940984031970165208097600696883775089366333054426981100566929956269766505443559280395219897124126720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44339629207283826160032331639537675905849498413411035850007636940984031970165208097600696883775089366333054426981100566929956269766505443559280395219897124126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239 : Int) * (22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 : Int) = (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239 : Int) * 1 * 44339629207283826160032331639537675905849498413411035850007636940984031970165208097600696883775089366333054426981100566929956269766505443559280395219897124126720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2)))) = N3.frac (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239) (22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G035082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G035082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G035082E2LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G035082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((73633117791 : Int) * 1099511627776 - (1178129884655 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G035082E2LogUp - q11EdgeS004G035082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1178129884655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1178129884655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1178129884655 : Int) = (1 : Int) * 1099511627776 * (1178129884655 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G035082E2LogUp - q11EdgeS004G035082E2LogDown) / q11EdgeS004G035082E2LogDown) = N3.frac (1) (1178129884655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((227530908948847657568432622091591938613317883058145255356030408426723221139740940838248575596929569927909808804250968682821944812459652456 : Int) * 22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 - (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239 : Int) * 3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935) * (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 : Int) = (39298152845062525489812651898286554780032066073106618330816335338323989160712265055500167303340665535397603875204868284233514610704565938024303752270153932881823 : Int) * 3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 * 22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) = N3.frac (39298152845062525489812651898286554780032066073106618330816335338323989160712265055500167303340665535397603875204868284233514610704565938024303752270153932881823) (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G035082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((39298152845062525489812651898286554780032066073106618330816335338323989160712265055500167303340665535397603875204868284233514610704565938024303752270153932881823 : Int) * 1 + (0 : Int) * 569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240) * (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 : Int) = (39298152845062525489812651898286554780032066073106618330816335338323989160712265055500167303340665535397603875204868284233514610704565938024303752270153932881823 : Int) * 569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) + ((q11EdgeS004G035082E2LogK : Rat) * L2.lo)) = N3.frac (39298152845062525489812651898286554780032066073106618330816335338323989160712265055500167303340665535397603875204868284233514610704565938024303752270153932881823) (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (341415144896085461432248953624440104475041137783264976045058804445577046170272102351525366005068188120764519087754474365360663277202091915406459043193207855775744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((227530908948847657568432622091591938613317883058145255356030408426723221139740940838248575596929569927909808804250968682821944812459652456 : Int) * 22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 + (4383331693070657329679176298416737488090467505859303987251032376789979386137408766732078604857172501863272645085639135446631950685995532648239 : Int) * 3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935) * (341415144896085461432248953624440104475041137783264976045058804445577046170272102351525366005068188120764519087754474365360663277202091915406459043193207855775744 : Int) = (23578891707037515428894207285548178622137869635099485631676200383460956303759156238431465475036589336586583354723834027928906235060424934570846332490754765294855 : Int) * 3294578015468098010101077235301905294860030729592796953624630479528727999342055868907764487598945970736052279951447366181581127199680073935 * 22169814603641913080016165819768837952924749206705517925003818470492015985082604048800348441887544683166527213490550283464978134883252721779640197609948562063360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) = N3.frac (23578891707037515428894207285548178622137869635099485631676200383460956303759156238431465475036589336586583354723834027928906235060424934570846332490754765294855) (341415144896085461432248953624440104475041137783264976045058804445577046170272102351525366005068188120764519087754474365360663277202091915406459043193207855775744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (341415144896085461432248953624440104475041137783264976045058804445577046170272102351525366005068188120764519087754474365360663277202091915406459043193207855775744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1178129884655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23578891707037515428894207285548178622137869635099485631676200383460956303759156238431465475036589336586583354723834027928906235060424934570846332490754765294855 : Int) * 1178129884655 + (1 : Int) * 341415144896085461432248953624440104475041137783264976045058804445577046170272102351525366005068188120764519087754474365360663277202091915406459043193207855775744) * (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 : Int) = (117894458536636547879119977287614869879200506440115726411811384746154570095529035259321860057357790762518982233677519460915591952837123952356920121125255378321699 : Int) * 341415144896085461432248953624440104475041137783264976045058804445577046170272102351525366005068188120764519087754474365360663277202091915406459043193207855775744 * 1178129884655 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) + ((q11EdgeS004G035082E2LogUp - q11EdgeS004G035082E2LogDown) / q11EdgeS004G035082E2LogDown)) = N3.frac (117894458536636547879119977287614869879200506440115726411811384746154570095529035259321860057357790762518982233677519460915591952837123952356920121125255378321699) (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G035082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((117894458536636547879119977287614869879200506440115726411811384746154570095529035259321860057357790762518982233677519460915591952837123952356920121125255378321699 : Int) * 1 + (0 : Int) * 1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720) * (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 : Int) = (117894458536636547879119977287614869879200506440115726411811384746154570095529035259321860057357790762518982233677519460915591952837123952356920121125255378321699 : Int) * 1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) + ((q11EdgeS004G035082E2LogUp - q11EdgeS004G035082E2LogDown) / q11EdgeS004G035082E2LogDown)) + ((q11EdgeS004G035082E2LogK : Rat) * L2.hi)) = N3.frac (117894458536636547879119977287614869879200506440115726411811384746154570095529035259321860057357790762518982233677519460915591952837123952356920121125255378321699) (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (75934726357 : Int) * 569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 ≤ (39298152845062525489812651898286554780032066073106618330816335338323989160712265055500167303340665535397603875204868284233514610704565938024303752270153932881823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231818401894897946345235097073484033034242921441794901484234164597911084917327118304555625353448939924318158450545876831990105112040785648947802696058386375507968 rfl
  have hInt114 : (39298152845062525489812651898286554780032066073106618330816335338323989160712265055500167303340665535397603875204868284233514610704565938024303752270153932881823 : Int) * 1099511627776 < ((75934726357 : Int)+1) * 569025241493475769053748256040733507458401896305441626741764674075961743617120170585875610008446980201274198479590790608934438795336819859010765071988679759626240 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337206839598577822708513158967249474424158974863646725257530509478050658699793052281319984654998040276956040029044913776944333683296034210062962375930293384118271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) + ((q11EdgeS004G035082E2LogK : Rat) * L2.lo))) = N3.frac (75934726357) 1099511627776 := root129_rdn_cert (75934726357 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((75934726359 : Int)-1) * 1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 < (117894458536636547879119977287614869879200506440115726411811384746154570095529035259321860057357790762518982233677519460915591952837123952356920121125255378321699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581540394464631459887116734096281129629210073932584386965393400508901545525641672112298716526862332429074831010282119743951030950468155163382920539454718202609663 rfl
  have hInt118 : (117894458536636547879119977287614869879200506440115726411811384746154570095529035259321860057357790762518982233677519460915591952837123952356920121125255378321699 : Int) * 1099511627776 ≤ (75934726359 : Int) * 1707075724480427307161244768122200522375205688916324880225294022227885230851360511757626830025340940603822595438772371826803316386010459577032295215966039278878720 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1125535330015795847274128034025919392745995614983740493259900621718983685325718839645328113498478608174747764428490252082852285435542304413649374676511321076269056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) + ((q11EdgeS004G035082E2LogUp - q11EdgeS004G035082E2LogDown) / q11EdgeS004G035082E2LogDown)) + ((q11EdgeS004G035082E2LogK : Rat) * L2.hi))) = N3.frac (75934726359) 1099511627776 := root129_rup_cert (75934726359 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G035082E2LogPositive.lo = N3.frac (75934726357) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G035082E2LogPositive.hi = N3.frac (75934726359) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (75934726357 : Int) * 1099511627776 = (75934726357 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) + ((q11EdgeS004G035082E2LogK : Rat) * L2.lo))) = q11EdgeS004G035082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (75934726359 : Int) * 1099511627776 = (75934726359 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082E2LogY * q11EdgeS004G035082E2LogP6) / ((1 : Rat) - (q11EdgeS004G035082E2LogY ^ 2))))) + ((q11EdgeS004G035082E2LogUp - q11EdgeS004G035082E2LogDown) / q11EdgeS004G035082E2LogDown)) + ((q11EdgeS004G035082E2LogK : Rat) * L2.hi))) = q11EdgeS004G035082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G035082E2LogValue : QI := ⟨((75934726357 : Rat) / 1099511627776), ((75934726359 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082E2LogValue_exact : logI q11EdgeS004G035082E2LogArgument = q11EdgeS004G035082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082E2LogArgument q11EdgeS004G035082E2LogK q11EdgeS004G035082E2LogPositive q11EdgeS004G035082E2LogValue q11EdgeS004G035082E2LogK_exact q11EdgeS004G035082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E2LogArgument = N3.frac (1190773852307262918673427475310468241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (1190773852307262918673427475310468241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190773852307262918673427475310468240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082E2LogPositive.lo = N3.frac (75934726357) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082E2LogPositive.hi = N3.frac (75934726359) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G035082E2LogValue.lo = N3.frac (75934726357) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082E2LogValue.hi = N3.frac (75934726359) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (75934726357 : Int) * 1099511627776 = (75934726357 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082E2LogPositive.lo = q11EdgeS004G035082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75934726359 : Int) * 1099511627776 = (75934726359 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G035082E2LogPositive.hi = q11EdgeS004G035082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082E2AtanMagnitude : Rat := ((269370784226579671 : Rat) / 1057456019375000000)
def q11EdgeS004G035082E2AtanReduced : Rat := ((269370784226579671 : Rat) / 1057456019375000000)
def q11EdgeS004G035082E2AtanRatio : Rat := ((20027117531318684 : Rat) / 4499194861726579671)
def q11EdgeS004G035082E2AtanDown : Rat := ((1223554951 : Rat) / 274877906944)
def q11EdgeS004G035082E2AtanUp : Rat := ((4894219805 : Rat) / 1099511627776)
def q11EdgeS004G035082E2AtanIndex : Nat := 1
theorem q11EdgeS004G035082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082E2AtanArgument = q11EdgeS004G035082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082E2AtanArgument = N3.frac (-269370784226579671) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-269370784226579671 : Int) * 1 < (0 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269370784226579670 rfl
  have hBridge6 : q11EdgeS004G035082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G035082E2AtanArgument) = N3.frac (269370784226579671) (1057456019375000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-269370784226579671) (1057456019375000000))
  have hBridge8 : q11EdgeS004G035082E2AtanMagnitude = N3.frac (269370784226579671) (1057456019375000000) := rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (269370784226579671 : Int) * 1057456019375000000 = (269370784226579671 : Int) * 1057456019375000000 := rfl
  have hBridge12 : (-q11EdgeS004G035082E2AtanArgument) = q11EdgeS004G035082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G035082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082E2AtanMagnitude = q11EdgeS004G035082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G035082E2AtanMagnitude = N3.frac (269370784226579671) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (269370784226579671 : Int) * 1 ≤ (1 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788085235148420329 rfl
  have hBridge6 : q11EdgeS004G035082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082E2AtanReduced = N3.frac (269370784226579671) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (269370784226579671 : Int) * 1057456019375000000 = (269370784226579671 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082E2AtanMagnitude = q11EdgeS004G035082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082E2AtanIndex_exact : atIdx q11EdgeS004G035082E2AtanReduced = q11EdgeS004G035082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G035082E2AtanReduced = N3.frac (269370784226579671) (1057456019375000000) := rfl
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
  have hInt12 : (1 : Int) * 1057456019375000000 ≤ (269370784226579671 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097510254437637368 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (269370784226579671 : Int) * 8 < (3 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017401784312362631 rfl
  have hBridge25 : q11EdgeS004G035082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G035082E2AtanIndex]
theorem q11EdgeS004G035082E2AtanRatio_exact : (q11EdgeS004G035082E2AtanReduced - (q11EdgeS004G035082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082E2AtanReduced * ((q11EdgeS004G035082E2AtanIndex : Rat) / 4)) = q11EdgeS004G035082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G035082E2AtanReduced = N3.frac (269370784226579671) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G035082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G035082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((269370784226579671 : Int) * 4 - (1 : Int) * 1057456019375000000) * (1057456019375000000 : Int) = (5006779382829671 : Int) * 1057456019375000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082E2AtanReduced - ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (5006779382829671) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269370784226579671 : Int) * (1 : Int) * (4229824077500000000 : Int) = (269370784226579671 : Int) * 1057456019375000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082E2AtanReduced * ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (269370784226579671) (4229824077500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4229824077500000000 + (269370784226579671 : Int) * 1) * (4229824077500000000 : Int) = (4499194861726579671 : Int) * 1 * 4229824077500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082E2AtanReduced * ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4499194861726579671) (4229824077500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4229824077500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4499194861726579671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4499194861726579671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5006779382829671 : Int) * 4229824077500000000 * (4499194861726579671 : Int) = (20027117531318684 : Int) * 1057456019375000000 * (4499194861726579671 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082E2AtanReduced - ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082E2AtanReduced * ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20027117531318684) (4499194861726579671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082E2AtanRatio = N3.frac (20027117531318684) (4499194861726579671) := rfl
  have hInt35 : (4499194861726579671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4499194861726579671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20027117531318684 : Int) * 4499194861726579671 = (20027117531318684 : Int) * 4499194861726579671 := rfl
  have hBridge38 : ((q11EdgeS004G035082E2AtanReduced - ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082E2AtanReduced * ((q11EdgeS004G035082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082E2AtanDown_exact : rdn q11EdgeS004G035082E2AtanRatio = q11EdgeS004G035082E2AtanDown := by
  have hBridge1 : q11EdgeS004G035082E2AtanRatio = N3.frac (20027117531318684) (4499194861726579671) := rfl
  have hInt2 : 0 < (4499194861726579671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4894219804 : Int) * 4499194861726579671 ≤ (20027117531318684 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2204205045650162300 rfl
  have hInt4 : (20027117531318684 : Int) * 1099511627776 < ((4894219804 : Int)+1) * 4499194861726579671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294989816076417370 rfl
  have hBridge5 : (rdn q11EdgeS004G035082E2AtanRatio) = N3.frac (4894219804) 1099511627776 := root129_rdn_cert (4894219804 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4894219804 : Int) * 274877906944 = (1223554951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082E2AtanRatio) = q11EdgeS004G035082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082E2AtanUp_exact : rup q11EdgeS004G035082E2AtanRatio = q11EdgeS004G035082E2AtanUp := by
  have hBridge1 : q11EdgeS004G035082E2AtanRatio = N3.frac (20027117531318684) (4499194861726579671) := rfl
  have hInt2 : 0 < (4499194861726579671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4894219805 : Int)-1) * 4499194861726579671 < (20027117531318684 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2204205045650162299 rfl
  have hInt4 : (20027117531318684 : Int) * 1099511627776 ≤ (4894219805 : Int) * 4499194861726579671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2294989816076417371 rfl
  have hBridge5 : (rup q11EdgeS004G035082E2AtanRatio) = N3.frac (4894219805) 1099511627776 := root129_rup_cert (4894219805 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082E2AtanUp = N3.frac (4894219805) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4894219805 : Int) * 1099511627776 = (4894219805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082E2AtanRatio) = q11EdgeS004G035082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082E2AtanH0 : Rat := ((8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G035082E2AtanH1 : Rat := ((37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G035082E2AtanH2 : Rat := ((298927658017706102186485222843980886197757811347583661727591997051120533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G035082E2AtanH3 : Rat := ((565181376468844070806572588779305348169458179295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G035082E2AtanH4 : Rat := ((831123027204594508098887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G035082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082E2AtanP1 : Rat := ((1497086718116612401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G035082E2AtanP2 : Rat := ((2241268641561169277395978288066984801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G035082E2AtanP3 : Rat := ((3355373515012489027317633059486040895800333864475117201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G035082E2AtanP4 : Rat := ((5023285123645449088755383511015919512211144863314777751648488339565009601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G035082E2AtanP5 : Rat := ((7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G035082E2AtanP6 : Rat := ((11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G035082E2AtanH6_exact : hsum (-q11EdgeS004G035082E2AtanDown ^ 2) 6 0 = q11EdgeS004G035082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge8 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (-1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082E2AtanH5_exact : hsum (-q11EdgeS004G035082E2AtanDown ^ 2) 5 1 = q11EdgeS004G035082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge8 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (-1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1497086718116612401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH6)) = q11EdgeS004G035082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E2AtanDown ^ 2) 5 0 q11EdgeS004G035082E2AtanH6 q11EdgeS004G035082E2AtanH5 q11EdgeS004G035082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7bbcea29fa695440 : q11EdgeS004G035082E2AtanH4 = N3.frac (831123027204594508098887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanH4_exact : hsum (-q11EdgeS004G035082E2AtanDown ^ 2) 4 2 = q11EdgeS004G035082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge8 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (-1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E2AtanH4 = N3.frac (831123027204594508098887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7bbcea29fa695440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1497086718116612401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1497086718116612401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH5) = N3.frac (-1497086718116612401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1497086718116612401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831123027204594508098887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH5)) = N3.frac (831123027204594508098887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831123027204594508098887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831123027204594508098887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH5)) = q11EdgeS004G035082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E2AtanDown ^ 2) 4 1 q11EdgeS004G035082E2AtanH5 q11EdgeS004G035082E2AtanH4 q11EdgeS004G035082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_947c9274b7b8b9f9 : q11EdgeS004G035082E2AtanH3 = N3.frac (565181376468844070806572588779305348169458179295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanH3_exact : hsum (-q11EdgeS004G035082E2AtanDown ^ 2) 3 3 = q11EdgeS004G035082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge8 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (-1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E2AtanH3 = N3.frac (565181376468844070806572588779305348169458179295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_947c9274b7b8b9f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E2AtanH4 = N3.frac (831123027204594508098887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7bbcea29fa695440
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1497086718116612401 : Int) * (831123027204594508098887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-1244263245148870358379303242103691158497687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH4) = N3.frac (-1244263245148870358379303242103691158497687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-1244263245148870358379303242103691158497687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565181376468844070806572588779305348169458179295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH4)) = N3.frac (565181376468844070806572588779305348169458179295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565181376468844070806572588779305348169458179295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565181376468844070806572588779305348169458179295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH4)) = q11EdgeS004G035082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E2AtanDown ^ 2) 3 2 q11EdgeS004G035082E2AtanH4 q11EdgeS004G035082E2AtanH3 q11EdgeS004G035082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a6951903aafd0311 : q11EdgeS004G035082E2AtanH2 = N3.frac (298927658017706102186485222843980886197757811347583661727591997051120533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanH2_exact : hsum (-q11EdgeS004G035082E2AtanDown ^ 2) 2 4 = q11EdgeS004G035082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge8 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (-1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E2AtanH2 = N3.frac (298927658017706102186485222843980886197757811347583661727591997051120533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a6951903aafd0311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E2AtanH3 = N3.frac (565181376468844070806572588779305348169458179295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_947c9274b7b8b9f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1497086718116612401 : Int) * (565181376468844070806572588779305348169458179295 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-846125532038371356528088178555742306169201909241188576966678437295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH3) = N3.frac (-846125532038371356528088178555742306169201909241188576966678437295) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-846125532038371356528088178555742306169201909241188576966678437295 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298927658017706102186485222843980886197757811347583661727591997051120533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH3)) = N3.frac (298927658017706102186485222843980886197757811347583661727591997051120533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298927658017706102186485222843980886197757811347583661727591997051120533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298927658017706102186485222843980886197757811347583661727591997051120533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH3)) = q11EdgeS004G035082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E2AtanDown ^ 2) 2 3 q11EdgeS004G035082E2AtanH3 q11EdgeS004G035082E2AtanH2 q11EdgeS004G035082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0f9447a3e7e4909 : q11EdgeS004G035082E2AtanH1 = N3.frac (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanH1_exact : hsum (-q11EdgeS004G035082E2AtanDown ^ 2) 1 5 = q11EdgeS004G035082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge8 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (-1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E2AtanH1 = N3.frac (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b0f9447a3e7e4909
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E2AtanH2 = N3.frac (298927658017706102186485222843980886197757811347583661727591997051120533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a6951903aafd0311
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1497086718116612401 : Int) * (298927658017706102186485222843980886197757811347583661727591997051120533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-447520626496012686337689395311311362559389400286845480563929689250754027695896779093529733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH2) = N3.frac (-447520626496012686337689395311311362559389400286845480563929689250754027695896779093529733) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-447520626496012686337689395311311362559389400286845480563929689250754027695896779093529733 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH2)) = N3.frac (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH2)) = q11EdgeS004G035082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E2AtanDown ^ 2) 1 4 q11EdgeS004G035082E2AtanH2 q11EdgeS004G035082E2AtanH1 q11EdgeS004G035082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b06a0883a3b9082 : q11EdgeS004G035082E2AtanH0 = N3.frac (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanH0_exact : hsum (-q11EdgeS004G035082E2AtanDown ^ 2) 0 6 = q11EdgeS004G035082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge8 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (-1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082E2AtanH0 = N3.frac (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0b06a0883a3b9082
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082E2AtanH1 = N3.frac (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b0f9447a3e7e4909
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1497086718116612401 : Int) * (37643977322034806861554538632409997104868576525546215066275311574379715665598766433490089978747 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-56356298465901272664840593652896040338489785230763599768988440664656279621295951474225029348254522184473726641547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH1) = N3.frac (-56356298465901272664840593652896040338489785230763599768988440664656279621295951474225029348254522184473726641547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-56356298465901272664840593652896040338489785230763599768988440664656279621295951474225029348254522184473726641547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH1)) = N3.frac (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082E2AtanDown ^ 2)) * q11EdgeS004G035082E2AtanH1)) = q11EdgeS004G035082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082E2AtanDown ^ 2) 0 5 q11EdgeS004G035082E2AtanH1 q11EdgeS004G035082E2AtanH0 q11EdgeS004G035082E2AtanH1_exact hBridge33
theorem q11EdgeS004G035082E2AtanP0_exact : (q11EdgeS004G035082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6bafe23194833341 : q11EdgeS004G035082E2AtanP1 = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanP1_exact : (q11EdgeS004G035082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G035082E2AtanP1 = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6bafe23194833341
  have hBridge2 : q11EdgeS004G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge10 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1497086718116612401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2AtanP0 * (q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1497086718116612401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1497086718116612401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E2AtanP0 * (q11EdgeS004G035082E2AtanDown ^ 2)) = q11EdgeS004G035082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2AtanDown ^ 2) 0 q11EdgeS004G035082E2AtanP0 q11EdgeS004G035082E2AtanP1 q11EdgeS004G035082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e78e8e28ac73331c : q11EdgeS004G035082E2AtanP2 = N3.frac (2241268641561169277395978288066984801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanP2_exact : (q11EdgeS004G035082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G035082E2AtanP2 = N3.frac (2241268641561169277395978288066984801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e78e8e28ac73331c
  have hBridge2 : q11EdgeS004G035082E2AtanP1 = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6bafe23194833341
  have hBridge3 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge10 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1497086718116612401 : Int) * (1497086718116612401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2241268641561169277395978288066984801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2AtanP1 * (q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (2241268641561169277395978288066984801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2241268641561169277395978288066984801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2241268641561169277395978288066984801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E2AtanP1 * (q11EdgeS004G035082E2AtanDown ^ 2)) = q11EdgeS004G035082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2AtanDown ^ 2) 1 q11EdgeS004G035082E2AtanP1 q11EdgeS004G035082E2AtanP2 q11EdgeS004G035082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b5082a38a5096e51 : q11EdgeS004G035082E2AtanP3 = N3.frac (3355373515012489027317633059486040895800333864475117201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanP3_exact : (q11EdgeS004G035082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G035082E2AtanP3 = N3.frac (3355373515012489027317633059486040895800333864475117201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b5082a38a5096e51
  have hBridge2 : q11EdgeS004G035082E2AtanP2 = N3.frac (2241268641561169277395978288066984801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e78e8e28ac73331c
  have hBridge3 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge10 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2241268641561169277395978288066984801 : Int) * (1497086718116612401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3355373515012489027317633059486040895800333864475117201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2AtanP2 * (q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (3355373515012489027317633059486040895800333864475117201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3355373515012489027317633059486040895800333864475117201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3355373515012489027317633059486040895800333864475117201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E2AtanP2 * (q11EdgeS004G035082E2AtanDown ^ 2)) = q11EdgeS004G035082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2AtanDown ^ 2) 2 q11EdgeS004G035082E2AtanP2 q11EdgeS004G035082E2AtanP3 q11EdgeS004G035082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_705e5e1d69cab384 : q11EdgeS004G035082E2AtanP4 = N3.frac (5023285123645449088755383511015919512211144863314777751648488339565009601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanP4_exact : (q11EdgeS004G035082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G035082E2AtanP4 = N3.frac (5023285123645449088755383511015919512211144863314777751648488339565009601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_705e5e1d69cab384
  have hBridge2 : q11EdgeS004G035082E2AtanP3 = N3.frac (3355373515012489027317633059486040895800333864475117201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b5082a38a5096e51
  have hBridge3 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge10 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3355373515012489027317633059486040895800333864475117201 : Int) * (1497086718116612401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5023285123645449088755383511015919512211144863314777751648488339565009601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2AtanP3 * (q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (5023285123645449088755383511015919512211144863314777751648488339565009601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5023285123645449088755383511015919512211144863314777751648488339565009601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5023285123645449088755383511015919512211144863314777751648488339565009601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E2AtanP3 * (q11EdgeS004G035082E2AtanDown ^ 2)) = q11EdgeS004G035082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2AtanDown ^ 2) 3 q11EdgeS004G035082E2AtanP3 q11EdgeS004G035082E2AtanP4 q11EdgeS004G035082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6739fca40ceda43c : q11EdgeS004G035082E2AtanP5 = N3.frac (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanP5_exact : (q11EdgeS004G035082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G035082E2AtanP5 = N3.frac (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6739fca40ceda43c
  have hBridge2 : q11EdgeS004G035082E2AtanP4 = N3.frac (5023285123645449088755383511015919512211144863314777751648488339565009601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_705e5e1d69cab384
  have hBridge3 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge10 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5023285123645449088755383511015919512211144863314777751648488339565009601 : Int) * (1497086718116612401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2AtanP4 * (q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E2AtanP4 * (q11EdgeS004G035082E2AtanDown ^ 2)) = q11EdgeS004G035082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2AtanDown ^ 2) 4 q11EdgeS004G035082E2AtanP4 q11EdgeS004G035082E2AtanP5 q11EdgeS004G035082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d5bef6144b3a4b81 : q11EdgeS004G035082E2AtanP6 = N3.frac (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanP6_exact : (q11EdgeS004G035082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G035082E2AtanP6 = N3.frac (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d5bef6144b3a4b81
  have hBridge2 : q11EdgeS004G035082E2AtanP5 = N3.frac (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6739fca40ceda43c
  have hBridge3 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1223554951 : Int) * (1223554951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1497086718116612401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082E2AtanDown ^ 2) = (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanDown) := pow_two q11EdgeS004G035082E2AtanDown
  have hBridge10 : (q11EdgeS004G035082E2AtanDown ^ 2) = N3.frac (1497086718116612401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7520293439922366911096765496301167161183720109984169646584807550341761704496758583160662001 : Int) * (1497086718116612401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082E2AtanP5 * (q11EdgeS004G035082E2AtanDown ^ 2)) = N3.frac (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082E2AtanP5 * (q11EdgeS004G035082E2AtanDown ^ 2)) = q11EdgeS004G035082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082E2AtanDown ^ 2) 5 q11EdgeS004G035082E2AtanP5 q11EdgeS004G035082E2AtanP6 q11EdgeS004G035082E2AtanP5_exact hBridge19
def q11EdgeS004G035082E2AtanSeries : QI := ⟨((10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609 : Rat) / (45045 * 2 ^ 494)), ((10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G035082E2AtanShifted : QI := ⟨((54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G035082E2AtanPositive : QI := ⟨((54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G035082E2AtanValue : QI := ⟨((-274251076147 : Rat) / 1099511627776), ((-274251076145 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d4212ebbd112c375 : q11EdgeS004G035082E2AtanSeries.lo = N3.frac (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8949614e3cbe346 : q11EdgeS004G035082E2AtanSeries.hi = N3.frac (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanSeries_exact : atser q11EdgeS004G035082E2AtanRatio = q11EdgeS004G035082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082E2AtanRatio q11EdgeS004G035082E2AtanDown q11EdgeS004G035082E2AtanUp q11EdgeS004G035082E2AtanH0 q11EdgeS004G035082E2AtanP6 q11EdgeS004G035082E2AtanSeries
    q11EdgeS004G035082E2AtanDown_exact q11EdgeS004G035082E2AtanUp_exact q11EdgeS004G035082E2AtanH0_exact q11EdgeS004G035082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E2AtanDown = N3.frac (1223554951) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G035082E2AtanUp = N3.frac (4894219805) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082E2AtanH0 = N3.frac (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0b06a0883a3b9082
  have hBridge7 : q11EdgeS004G035082E2AtanP6 = N3.frac (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d5bef6144b3a4b81
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1223554951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223554951 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1223554951 : Int) * (8532940610608213503136514781093698468622242545974942530427783301916299464860243377082927810794166288940000900424178293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (10440521730698642753027736689291875956183863015850486055045382407014815997828401307094776260472793404749834643658461350506878643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanH0) = N3.frac (10440521730698642753027736689291875956183863015850486055045382407014815997828401307094776260472793404749834643658461350506878643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1223554951 : Int) * (11258531425247265927979550896379102852763548256254787172298107538682343667091419351833545056884125682686074401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (13775431866350378625392988926021139268437063501267961562116639526885205610153201917553144982232148612356801312097909351 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanP6) = N3.frac (13775431866350378625392988926021139268437063501267961562116639526885205610153201917553144982232148612356801312097909351) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13775431866350378625392988926021139268437063501267961562116639526885205610153201917553144982232148612356801312097909351 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (13775431866350378625392988926021139268437063501267961562116639526885205610153201917553144982232148612356801312097909351 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanP6) / (13 : Rat)) = N3.frac (13775431866350378625392988926021139268437063501267961562116639526885205610153201917553144982232148612356801312097909351) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((10440521730698642753027736689291875956183863015850486055045382407014815997828401307094776260472793404749834643658461350506878643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (13775431866350378625392988926021139268437063501267961562116639526885205610153201917553144982232148612356801312097909351 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanH0) - ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanP6) / (13 : Rat))) = N3.frac (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((10440521730698642753027736689291875956183863015850486055045382407014815997828401307094776260472793404749834643658461350506878643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (13775431866350378625392988926021139268437063501267961562116639526885205610153201917553144982232148612356801312097909351 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10255225736022477752127360465266586671565140360019100777235551280008343361388575937465637781130297959087994214746676757709116516623166990119631342763039 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanH0) + ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanP6) / (13 : Rat))) = N3.frac (10255225736022477752127360465266586671565140360019100777235551280008343361388575937465637781130297959087994214746676757709116516623166990119631342763039) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4894219805 : Int) * 274877906944 - (1223554951 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G035082E2AtanUp - q11EdgeS004G035082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10255225736022477752127360465266586671565140360019100777235551280008343361388575937465637781130297959087994214746676757709116516623166990119631342763039 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanH0) + ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G035082E2AtanUp - q11EdgeS004G035082E2AtanDown)) = N3.frac (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082E2AtanSeries.lo = N3.frac (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4212ebbd112c375
  have hBridge52 : q11EdgeS004G035082E2AtanSeries.hi = N3.frac (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8949614e3cbe346
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanH0) - ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanP6) / (13 : Rat))) = q11EdgeS004G035082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanH0) + ((q11EdgeS004G035082E2AtanDown * q11EdgeS004G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G035082E2AtanUp - q11EdgeS004G035082E2AtanDown)) = q11EdgeS004G035082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e77059c7d9dd5c50 : q11EdgeS004G035082E2AtanShifted.lo = N3.frac (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3eab9f929254c28 : q11EdgeS004G035082E2AtanShifted.hi = N3.frac (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanShifted_exact : atanS q11EdgeS004G035082E2AtanReduced = q11EdgeS004G035082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082E2AtanReduced q11EdgeS004G035082E2AtanRatio q11EdgeS004G035082E2AtanIndex q11EdgeS004G035082E2AtanSeries q11EdgeS004G035082E2AtanShifted
    q11EdgeS004G035082E2AtanIndex_exact q11EdgeS004G035082E2AtanRatio_exact q11EdgeS004G035082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082E2AtanSeries.lo = N3.frac (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4212ebbd112c375
  have hBridge9 : q11EdgeS004G035082E2AtanSeries.hi = N3.frac (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8949614e3cbe346
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (10255225736022477752127360465171122928731332236145127363978224784878074511324788963840169469208983484209632525458033462982247726739534357026792830960609 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G035082E2AtanSeries.lo) = N3.frac (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (10255225738117866573624679657893421290849310872016526383133806769632645826802457328381990386328907615369688922630487815997389155664195222462731962252319 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G035082E2AtanSeries.hi) = N3.frac (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082E2AtanShifted.lo = N3.frac (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e77059c7d9dd5c50
  have hBridge21 : q11EdgeS004G035082E2AtanShifted.hi = N3.frac (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3eab9f929254c28
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G035082E2AtanSeries.lo) = q11EdgeS004G035082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G035082E2AtanSeries.hi) = q11EdgeS004G035082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f9055dbd70577dc8 : q11EdgeS004G035082E2AtanPositive.lo = N3.frac (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cf86d6e5afd6cfb : q11EdgeS004G035082E2AtanPositive.hi = N3.frac (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082E2AtanPositive_exact : atanP q11EdgeS004G035082E2AtanMagnitude = q11EdgeS004G035082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082E2AtanMagnitude q11EdgeS004G035082E2AtanReduced q11EdgeS004G035082E2AtanShifted q11EdgeS004G035082E2AtanPositive
    q11EdgeS004G035082E2AtanReduced_exact q11EdgeS004G035082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E2AtanMagnitude = N3.frac (269370784226579671) (1057456019375000000) := rfl
  have hInt5 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (269370784226579671 : Int) * 1 ≤ (1 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788085235148420329 rfl
  have hBridge8 : q11EdgeS004G035082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082E2AtanShifted.lo = N3.frac (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e77059c7d9dd5c50
  have hBridge10 : q11EdgeS004G035082E2AtanShifted.hi = N3.frac (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3eab9f929254c28
  have hBridge11 : q11EdgeS004G035082E2AtanPositive.lo = N3.frac (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9055dbd70577dc8
  have hBridge12 : q11EdgeS004G035082E2AtanPositive.hi = N3.frac (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cf86d6e5afd6cfb
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G035082E2AtanShifted.lo = q11EdgeS004G035082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G035082E2AtanShifted.hi = q11EdgeS004G035082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G035082E2AtanValue_exact : atanI q11EdgeS004G035082E2AtanArgument = q11EdgeS004G035082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082E2AtanArgument q11EdgeS004G035082E2AtanMagnitude q11EdgeS004G035082E2AtanPositive q11EdgeS004G035082E2AtanValue
    q11EdgeS004G035082E2AtanMagnitude_exact q11EdgeS004G035082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E2AtanArgument = N3.frac (-269370784226579671) (1057456019375000000) := rfl
  have hInt5 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-269370784226579671 : Int) * 1 < (0 : Int) * 1057456019375000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269370784226579670 rfl
  have hBridge8 : q11EdgeS004G035082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082E2AtanPositive.lo = N3.frac (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9055dbd70577dc8
  have hBridge10 : q11EdgeS004G035082E2AtanPositive.hi = N3.frac (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cf86d6e5afd6cfb
  have hBridge11 : (-q11EdgeS004G035082E2AtanPositive.hi) = N3.frac (-54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-274251076147 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205823803781494379578949404614790582120224999572369473159560857596769446976582180288904868193096698739177946487931898754026834610467211305740050841260720611697337827328 rfl
  have hInt14 : (-54804099964148615617728431154917573107342938274007322103235162001139852774527211321858210204796799352740773701403028847019017967215442175819525058057293496653746187247 : Int) * 1099511627776 < ((-274251076147 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13893639107542917393838169160261255758596255640667441669268400600613162359568354645968863701426732262219559937636478321481687365272696212419075686739279388302662172671 rfl
  have hBridge15 : (rdn (-q11EdgeS004G035082E2AtanPositive.hi)) = N3.frac (-274251076147) 1099511627776 := root129_rdn_cert (-274251076147 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G035082E2AtanPositive.lo) = N3.frac (-54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-274251076145 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205823804264658146152370932655610465685498425200187338566200024328864256128169574940755631730134339618673321549322003617737043126828709761925841403850403587280584310783 rfl
  have hInt19 : (-54804099963948783767094320900570858914348941396809448593039616850871309604022759786689238737162103174537433212676118219965798242285766444480784937162253081336666215441 : Int) * 1099511627776 ≤ (-274251076145 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13893638624379150820416641119441372193322830012849576262629233868518353207980959994118100164389091382724184876246373457771478848911197756233285124149596412719415689216 rfl
  have hBridge20 : (rup (-q11EdgeS004G035082E2AtanPositive.lo)) = N3.frac (-274251076145) 1099511627776 := root129_rup_cert (-274251076145 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G035082E2AtanValue.lo = N3.frac (-274251076147) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G035082E2AtanValue.hi = N3.frac (-274251076145) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274251076147 : Int) * 1099511627776 = (-274251076147 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G035082E2AtanPositive.hi)) = q11EdgeS004G035082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-274251076145 : Int) * 1099511627776 = (-274251076145 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G035082E2AtanPositive.lo)) = q11EdgeS004G035082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G035082E2 : EV := ⟨⟨((-1925387667 : Rat) / 549755813888), ((-3850775331 : Rat) / 1099511627776)⟩, ⟨((75934726357 : Rat) / 2199023255552), ((75934726359 : Rat) / 2199023255552)⟩, ⟨((-274251076147 : Rat) / 1099511627776), ((-274251076145 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G035082E2AtU_exact : edge q11EdgeS004G035082E2U q11EdgeS004G035082Y = q11EdgeS004G035082E2 := by
  refine q11Edge082_exact q11EdgeS004G035082E2U q11EdgeS004G035082Y q11EdgeS004G035082E2LogArgument q11EdgeS004G035082E2AtanArgument q11EdgeS004G035082E2LogValue q11EdgeS004G035082E2AtanValue q11EdgeS004G035082E2
    q11EdgeS004G035082E2LogArgument_exact q11EdgeS004G035082E2AtanArgument_exact q11EdgeS004G035082E2LogValue_exact q11EdgeS004G035082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082E2U = N3.frac (-269370784226579671) (1054187765894605000) := rfl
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
  have hInt16 : 0 < (1054187765894605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054187765894604999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-269370784226579671 : Int) * 1 < (0 : Int) * 1054187765894605000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269370784226579670 rfl
  have hBridge19 : q11EdgeS004G035082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082E2LogValue.lo = N3.frac (75934726357) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082E2LogValue.hi = N3.frac (75934726359) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (75934726357 : Int) * (2199023255552 : Int) = (75934726357 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.lo) = N3.frac (75934726357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (75934726359 : Int) * (2199023255552 : Int) = (75934726359 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.hi) = N3.frac (75934726359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082E2AtanValue.lo = N3.frac (-274251076147) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G035082E2AtanValue.hi = N3.frac (-274251076145) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((75934726359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2123088529193 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2123088529193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-269370784226579671 : Int) * (-2123088529193 : Int) * (2318183412920643920813096960000 : Int) = (571898022091173997760423835503 : Int) * 1054187765894605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.hi) - (1 : Rat))) = N3.frac (571898022091173997760423835503) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (-274251076147 : Int) * (28977292661508049010163712 : Int) = (-7250211282292915808703125 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.lo) = N3.frac (-7250211282292915808703125) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((571898022091173997760423835503 : Int) * 28977292661508049010163712 + (-7250211282292915808703125 : Int) * 2318183412920643920813096960000) * (2318183412920643920813096960000 : Int) = (-8118880492259266935826164497 : Int) * 2318183412920643920813096960000 * 28977292661508049010163712 := rfl
  have hBridge57 : ((q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.lo)) = N3.frac (-8118880492259266935826164497) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((75934726357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2123088529195 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2123088529195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (463636682584128784162619392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-269370784226579671 : Int) * (-2123088529195 : Int) * (463636682584128784162619392000 : Int) = (114379604418342547865775398969 : Int) * 1054187765894605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.lo) - (1 : Rat))) = N3.frac (114379604418342547865775398969) (463636682584128784162619392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (-274251076145 : Int) * (28977292661508049010163712 : Int) = (-7250211282240043007734375 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.hi) = N3.frac (-7250211282240043007734375) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (463636682584128784162619392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (463636682584128784162619392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((114379604418342547865775398969 : Int) * 28977292661508049010163712 + (-7250211282240043007734375 : Int) * 463636682584128784162619392000) * (463636682584128784162619392000 : Int) = (-1623776097498140257974601031 : Int) * 463636682584128784162619392000 * 28977292661508049010163712 := rfl
  have hBridge77 : ((q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.hi)) = N3.frac (-1623776097498140257974601031) (463636682584128784162619392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2318183412920643920813096960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-3850775334 : Int) * 2318183412920643920813096960000 ≤ (-8118880492259266935826164497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399953753233401140251174371328 rfl
  have hInt80 : (-8118880492259266935826164497 : Int) * 1099511627776 < ((-3850775334 : Int)+1) * 2318183412920643920813096960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918229659687242780561922588671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.lo))) = N3.frac (-3850775334) 1099511627776 := root129_rdn_cert (-3850775334 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (463636682584128784162619392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-3850775331 : Int)-1) * 463636682584128784162619392000 < (-1623776097498140257974601031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201336060586156886759460306943 rfl
  have hInt84 : (-1623776097498140257974601031 : Int) * 1099511627776 ≤ (-3850775331 : Int) * 463636682584128784162619392000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262300621997971897403159085056 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.hi))) = N3.frac (-3850775331) 1099511627776 := root129_rup_cert (-3850775331 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082E2.g.lo = N3.frac (-1925387667) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-3850775334 : Int) * 549755813888 = (-1925387667 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.lo))) = q11EdgeS004G035082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082E2.g.hi = N3.frac (-3850775331) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-3850775331 : Int) * 1099511627776 = (-3850775331 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082E2AtanValue.hi))) = q11EdgeS004G035082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082E2.l.lo = N3.frac (75934726357) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (75934726357 : Int) * 2199023255552 = (75934726357 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.lo) = q11EdgeS004G035082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082E2.l.hi = N3.frac (75934726359) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (75934726359 : Int) * 2199023255552 = (75934726359 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082E2LogValue.hi) = q11EdgeS004G035082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082E2.a.lo = N3.frac (-274251076147) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-274251076147 : Int) * 1099511627776 = (-274251076147 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G035082E2AtanValue.lo = q11EdgeS004G035082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082E2.a.hi = N3.frac (-274251076145) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-274251076145 : Int) * 1099511627776 = (-274251076145 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G035082E2AtanValue.hi = q11EdgeS004G035082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082E2_exact : edge (q11EdgeS004G035082X - 2) q11EdgeS004G035082Y = q11EdgeS004G035082E2 := by
  rw [q11EdgeS004G035082E2U_exact]
  exact q11EdgeS004G035082E2AtU_exact

end Li2Lean.P0.Q11Data
end
