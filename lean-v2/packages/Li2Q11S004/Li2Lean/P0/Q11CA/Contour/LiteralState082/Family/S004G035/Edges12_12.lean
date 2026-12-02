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
def q11EdgeS004G035082F03U : Rat := ((5528661928193747829 : Rat) / 1054187765894605000)
def q11EdgeS004G035082F03LogArgument : Rat := ((31684315949171430051078071845242213241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082F03AtanArgument : Rat := ((5528661928193747829 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082F03U_exact : q11EdgeS004G035082X + frequencyEdge 3 = q11EdgeS004G035082F03U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 2 + (7 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (5528661928193747829 : Int) * 1054187765894605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G035082X + frequencyEdge 3) = N3.frac (5528661928193747829) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082F03U = N3.frac (5528661928193747829) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5528661928193747829 : Int) * 1054187765894605000 = (5528661928193747829 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X + frequencyEdge 3) = q11EdgeS004G035082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082F03LogArgument_exact : q11EdgeS004G035082F03U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082F03LogArgument := by
  have hBridge1 : q11EdgeS004G035082F03U = N3.frac (5528661928193747829) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5528661928193747829 : Int) * (5528661928193747829 : Int) * (1111311845761858516815968106025000000 : Int) = (30566102716259009675687446845242213241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082F03U * q11EdgeS004G035082F03U) = N3.frac (30566102716259009675687446845242213241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03U ^ 2) = (q11EdgeS004G035082F03U * q11EdgeS004G035082F03U) := pow_two q11EdgeS004G035082F03U
  have hBridge8 : (q11EdgeS004G035082F03U ^ 2) = N3.frac (30566102716259009675687446845242213241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((30566102716259009675687446845242213241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (31684315949171430051078071845242213241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082F03U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (31684315949171430051078071845242213241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082F03LogArgument = N3.frac (31684315949171430051078071845242213241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31684315949171430051078071845242213241 : Int) * 1111311845761858516815968106025000000 = (31684315949171430051078071845242213241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082F03U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082F03AtanArgument_exact : q11EdgeS004G035082F03U / q11EdgeS004G035082Y = q11EdgeS004G035082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G035082F03U = N3.frac (5528661928193747829) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5528661928193747829 : Int) * 210837553178921 * (1057456019375000000 : Int) = (5528661928193747829 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082F03U / q11EdgeS004G035082Y) = N3.frac (5528661928193747829) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082F03AtanArgument = N3.frac (5528661928193747829) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5528661928193747829 : Int) * 1057456019375000000 = (5528661928193747829 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082F03U / q11EdgeS004G035082Y) = q11EdgeS004G035082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082F03LogK : Int := 5
def q11EdgeS004G035082F03LogDown : Rat := ((489810673095 : Rat) / 549755813888)
def q11EdgeS004G035082F03LogUp : Rat := ((979621346191 : Rat) / 1099511627776)
def q11EdgeS004G035082F03LogY : Rat := ((-59945140793 : Rat) / 1039566486983)
theorem q11EdgeS004G035082F03LogK_exact : logRed q11EdgeS004G035082F03LogArgument = q11EdgeS004G035082F03LogK := by
  have hBridge1 : q11EdgeS004G035082F03LogArgument = N3.frac (31684315949171430051078071845242213241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-549002336951907666147845736521779639 : Int) * 31684315949171430051078071845242213241 + (15652459358869477486311399146299198418 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082F03LogArgument.num = (31684315949171430051078071845242213241 : Int) ∧ q11EdgeS004G035082F03LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (-549002336951907666147845736521779639) (15652459358869477486311399146299198418) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 31684315949171430051078071845242213241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (31684315949171430051078071845242213241 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 31684315949171430051078071845242213241 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35561979064379472538110979392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31684315949171430051078071845242213241 : Int) * 1 * (35561979064379472538110979392800000000 : Int) = (31684315949171430051078071845242213241 : Int) * 1111311845761858516815968106025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082F03LogArgument / pow2z (5 : Int)) = N3.frac (31684315949171430051078071845242213241) (35561979064379472538110979392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (35561979064379472538110979392800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35561979064379472538110979392799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (31684315949171430051078071845242213241 : Int) * 3 ≤ (4 : Int) * 35561979064379472538110979392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47194968410003599999209702035473360277 rfl
  have hBridge42 : (q11EdgeS004G035082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (35561979064379472538110979392800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35561979064379472538110979392799999999 rfl
  have hInt45 : (2 : Int) * 35561979064379472538110979392800000000 ≤ (31684315949171430051078071845242213241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23928989718755345077012256750126639723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 119 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G035082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31684315949171430051078071845242213241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G035082F03LogDown_exact : rdn (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK) = q11EdgeS004G035082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogArgument = N3.frac (31684315949171430051078071845242213241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35561979064379472538110979392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31684315949171430051078071845242213241 : Int) * 1 * (35561979064379472538110979392800000000 : Int) = (31684315949171430051078071845242213241 : Int) * 1111311845761858516815968106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK) = N3.frac (31684315949171430051078071845242213241) (35561979064379472538110979392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35561979064379472538110979392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (979621346190 : Int) * 35561979064379472538110979392800000000 ≤ (31684315949171430051078071845242213241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14541969148159885827657048168810582016 rfl
  have hInt18 : (31684315949171430051078071845242213241 : Int) * 1099511627776 < ((979621346190 : Int)+1) * 35561979064379472538110979392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21020009916219586710453931223989417983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK)) = N3.frac (979621346190) 1099511627776 := root129_rdn_cert (979621346190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F03LogDown = N3.frac (489810673095) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (979621346190 : Int) * 549755813888 = (489810673095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK)) = q11EdgeS004G035082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F03LogUp_exact : rup (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK) = q11EdgeS004G035082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogArgument = N3.frac (31684315949171430051078071845242213241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35561979064379472538110979392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31684315949171430051078071845242213241 : Int) * 1 * (35561979064379472538110979392800000000 : Int) = (31684315949171430051078071845242213241 : Int) * 1111311845761858516815968106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK) = N3.frac (31684315949171430051078071845242213241) (35561979064379472538110979392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35561979064379472538110979392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((979621346191 : Int)-1) * 35561979064379472538110979392800000000 < (31684315949171430051078071845242213241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14541969148159885827657048168810582015 rfl
  have hInt18 : (31684315949171430051078071845242213241 : Int) * 1099511627776 ≤ (979621346191 : Int) * 35561979064379472538110979392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21020009916219586710453931223989417984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK)) = N3.frac (979621346191) 1099511627776 := root129_rup_cert (979621346191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F03LogUp = N3.frac (979621346191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (979621346191 : Int) * 1099511627776 = (979621346191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082F03LogArgument / pow2z q11EdgeS004G035082F03LogK)) = q11EdgeS004G035082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F03LogY_exact : logCoordinate q11EdgeS004G035082F03LogDown = q11EdgeS004G035082F03LogY := by
  have hBridge1 : q11EdgeS004G035082F03LogDown = N3.frac (489810673095) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((489810673095 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-59945140793 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082F03LogDown - (1 : Rat)) = N3.frac (-59945140793) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((489810673095 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1039566486983 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082F03LogDown + (1 : Rat)) = N3.frac (1039566486983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-59945140793 : Int) * 549755813888 * (1039566486983 : Int) = (-59945140793 : Int) * 549755813888 * (1039566486983 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082F03LogDown - (1 : Rat)) / (q11EdgeS004G035082F03LogDown + (1 : Rat))) = N3.frac (-59945140793) (1039566486983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082F03LogDown = ((q11EdgeS004G035082F03LogDown - (1 : Rat)) / (q11EdgeS004G035082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082F03LogDown = N3.frac (-59945140793) (1039566486983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt23 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-59945140793 : Int) * 1039566486983 = (-59945140793 : Int) * 1039566486983 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082F03LogDown = q11EdgeS004G035082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082F03LogH0 : Rat := ((5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652 : Rat) / 5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785)
def q11EdgeS004G035082F03LogH1 : Rat := ((1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683 : Rat) / 4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065)
def q11EdgeS004G035082F03LogH2 : Rat := ((876758087085758761420362245110577567139087206516019789032553076792910699872 : Rat) / 4373376448782555434731713747333831295996296560900504387737968452092668066585)
def q11EdgeS004G035082F03LogH3 : Rat := ((115922847008654956460551868826481591823356087197839 : Rat) / 809361080124714255869485295221426278831913386748053)
def q11EdgeS004G035082F03LogH4 : Rat := ((11920024068582168326884820 : Rat) / 106989149604959414935786611)
def q11EdgeS004G035082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F03LogP1 : Rat := ((3593419904692592668849 : Rat) / 1080698480858175908442289)
def q11EdgeS004G035082F03LogP2 : Rat := ((12912666611440921779692639345935380574984801 : Rat) / 1167909206529169200388867669872187992542443559521)
def q11EdgeS004G035082F03LogP3 : Rat := ((46400633224211260673629874520867713951487559403602339492201164049 : Rat) / 1262157705276350774814347401827945539970071157547043113344291039564983569)
def q11EdgeS004G035082F03LogP4 : Rat := ((166736959018221177206594095865256659015078641518225296513203286719249586926281381009601 : Rat) / 1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441)
def q11EdgeS004G035082F03LogP5 : Rat := ((599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249 : Rat) / 1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449)
def q11EdgeS004G035082F03LogP6 : Rat := ((2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401 : Rat) / 1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761)
theorem q11EdgeS004G035082F03LogH6_exact : hsum (q11EdgeS004G035082F03LogY ^ 2) 6 0 = q11EdgeS004G035082F03LogH6 := by
  have hBridge1 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt2 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge6 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge8 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082F03LogH5_exact : hsum (q11EdgeS004G035082F03LogY ^ 2) 5 1 = q11EdgeS004G035082F03LogH5 := by
  have hBridge1 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt2 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge6 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge8 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3593419904692592668849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1080698480858175908442289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH6)) = q11EdgeS004G035082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 5 0 q11EdgeS004G035082F03LogH6 q11EdgeS004G035082F03LogH5 q11EdgeS004G035082F03LogH6_exact hBridge32
theorem q11EdgeS004G035082F03LogH4_exact : hsum (q11EdgeS004G035082F03LogY ^ 2) 4 2 = q11EdgeS004G035082F03LogH4 := by
  have hBridge1 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt2 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge6 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge8 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogH4 = N3.frac (11920024068582168326884820) (106989149604959414935786611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11887683289439934992865179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3593419904692592668849 : Int) * (1 : Int) * (11887683289439934992865179 : Int) = (3593419904692592668849 : Int) * 1080698480858175908442289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH5) = N3.frac (3593419904692592668849) (11887683289439934992865179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11887683289439934992865179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106989149604959414935786611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11887683289439934992865179 + (3593419904692592668849 : Int) * 9) * (106989149604959414935786611 : Int) = (11920024068582168326884820 : Int) * 9 * 11887683289439934992865179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH5)) = N3.frac (11920024068582168326884820) (106989149604959414935786611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106989149604959414935786611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106989149604959414935786611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11920024068582168326884820 : Int) * 106989149604959414935786611 = (11920024068582168326884820 : Int) * 106989149604959414935786611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH5)) = q11EdgeS004G035082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 4 1 q11EdgeS004G035082F03LogH5 q11EdgeS004G035082F03LogH4 q11EdgeS004G035082F03LogH5_exact hBridge32
theorem q11EdgeS004G035082F03LogH3_exact : hsum (q11EdgeS004G035082F03LogY ^ 2) 3 3 = q11EdgeS004G035082F03LogH3 := by
  have hBridge1 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt2 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge6 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge8 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogH3 = N3.frac (115922847008654956460551868826481591823356087197839) (809361080124714255869485295221426278831913386748053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F03LogH4 = N3.frac (11920024068582168326884820) (106989149604959414935786611) := rfl
  have hInt19 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106989149604959414935786611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115623011446387750838497899317346611261701912392579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3593419904692592668849 : Int) * (11920024068582168326884820 : Int) * (115623011446387750838497899317346611261701912392579 : Int) = (42833651752457946007709929876425794522024972180 : Int) * 1080698480858175908442289 * 106989149604959414935786611 := rfl
  have hBridge23 : ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH4) = N3.frac (42833651752457946007709929876425794522024972180) (115623011446387750838497899317346611261701912392579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115623011446387750838497899317346611261701912392579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (809361080124714255869485295221426278831913386748053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115623011446387750838497899317346611261701912392579 + (42833651752457946007709929876425794522024972180 : Int) * 7) * (809361080124714255869485295221426278831913386748053 : Int) = (115922847008654956460551868826481591823356087197839 : Int) * 7 * 115623011446387750838497899317346611261701912392579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH4)) = N3.frac (115922847008654956460551868826481591823356087197839) (809361080124714255869485295221426278831913386748053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (809361080124714255869485295221426278831913386748053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (809361080124714255869485295221426278831913386748053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115922847008654956460551868826481591823356087197839 : Int) * 809361080124714255869485295221426278831913386748053 = (115922847008654956460551868826481591823356087197839 : Int) * 809361080124714255869485295221426278831913386748053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH4)) = q11EdgeS004G035082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 3 2 q11EdgeS004G035082F03LogH4 q11EdgeS004G035082F03LogH3 q11EdgeS004G035082F03LogH4_exact hBridge32
theorem q11EdgeS004G035082F03LogH2_exact : hsum (q11EdgeS004G035082F03LogY ^ 2) 2 4 = q11EdgeS004G035082F03LogH2 := by
  have hBridge1 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt2 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge6 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge8 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogH2 = N3.frac (876758087085758761420362245110577567139087206516019789032553076792910699872) (4373376448782555434731713747333831295996296560900504387737968452092668066585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F03LogH3 = N3.frac (115922847008654956460551868826481591823356087197839) (809361080124714255869485295221426278831913386748053) := rfl
  have hInt19 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (809361080124714255869485295221426278831913386748053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (874675289756511086946342749466766259199259312180100877547593690418533613317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3593419904692592668849 : Int) * (115922847008654956460551868826481591823356087197839 : Int) * (874675289756511086946342749466766259199259312180100877547593690418533613317 : Int) = (416559465849534894803899128762261587965578867183782296991877274875417311 : Int) * 1080698480858175908442289 * 809361080124714255869485295221426278831913386748053 := rfl
  have hBridge23 : ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH3) = N3.frac (416559465849534894803899128762261587965578867183782296991877274875417311) (874675289756511086946342749466766259199259312180100877547593690418533613317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (874675289756511086946342749466766259199259312180100877547593690418533613317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4373376448782555434731713747333831295996296560900504387737968452092668066585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 874675289756511086946342749466766259199259312180100877547593690418533613317 + (416559465849534894803899128762261587965578867183782296991877274875417311 : Int) * 5) * (4373376448782555434731713747333831295996296560900504387737968452092668066585 : Int) = (876758087085758761420362245110577567139087206516019789032553076792910699872 : Int) * 5 * 874675289756511086946342749466766259199259312180100877547593690418533613317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH3)) = N3.frac (876758087085758761420362245110577567139087206516019789032553076792910699872) (4373376448782555434731713747333831295996296560900504387737968452092668066585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4373376448782555434731713747333831295996296560900504387737968452092668066585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4373376448782555434731713747333831295996296560900504387737968452092668066585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (876758087085758761420362245110577567139087206516019789032553076792910699872 : Int) * 4373376448782555434731713747333831295996296560900504387737968452092668066585 = (876758087085758761420362245110577567139087206516019789032553076792910699872 : Int) * 4373376448782555434731713747333831295996296560900504387737968452092668066585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH3)) = q11EdgeS004G035082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 2 3 q11EdgeS004G035082F03LogH3 q11EdgeS004G035082F03LogH2 q11EdgeS004G035082F03LogH3_exact hBridge32
theorem q11EdgeS004G035082F03LogH1_exact : hsum (q11EdgeS004G035082F03LogY ^ 2) 1 5 = q11EdgeS004G035082F03LogH1 := by
  have hBridge1 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt2 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge6 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge8 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogH1 = N3.frac (1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683) (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F03LogH2 = N3.frac (876758087085758761420362245110577567139087206516019789032553076792910699872) (4373376448782555434731713747333831295996296560900504387737968452092668066585) := rfl
  have hInt19 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4373376448782555434731713747333831295996296560900504387737968452092668066585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3593419904692592668849 : Int) * (876758087085758761420362245110577567139087206516019789032553076792910699872 : Int) * (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) = (3150559961734167111699986623782789456006984722631113894714139298843039670210863519595276922687328 : Int) * 1080698480858175908442289 * 4373376448782555434731713747333831295996296560900504387737968452092668066585 := rfl
  have hBridge23 : ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH2) = N3.frac (3150559961734167111699986623782789456006984722631113894714139298843039670210863519595276922687328) (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 + (3150559961734167111699986623782789456006984722631113894714139298843039670210863519595276922687328 : Int) * 3) * (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) = (1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683 : Int) * 3 * 4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH2)) = N3.frac (1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683) (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683 : Int) * 4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 = (1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683 : Int) * 4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH2)) = q11EdgeS004G035082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 1 4 q11EdgeS004G035082F03LogH2 q11EdgeS004G035082F03LogH1 q11EdgeS004G035082F03LogH2_exact hBridge32
theorem q11EdgeS004G035082F03LogH0_exact : hsum (q11EdgeS004G035082F03LogY ^ 2) 0 6 = q11EdgeS004G035082F03LogH0 := by
  have hBridge1 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt2 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge6 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge8 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F03LogH0 = N3.frac (5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652) (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F03LogH1 = N3.frac (1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683) (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065) := rfl
  have hInt19 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3593419904692592668849 : Int) * (1578584321435144772353161171775644914904665642105755780202956407530055548437266376083528910483291683 : Int) * (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) = (5672516321880698998281352867727331905576745824679741169012372378577810903151355543641889064151716425391530633151494882867 : Int) * 1080698480858175908442289 * 4726301284420231815724383555455586376345975972149373998924726804693637526301166537691800900681813065 := rfl
  have hBridge23 : ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH1) = N3.frac (5672516321880698998281352867727331905576745824679741169012372378577810903151355543641889064151716425391530633151494882867) (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 + (5672516321880698998281352867727331905576745824679741169012372378577810903151355543641889064151716425391530633151494882867 : Int) * 1) * (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) = (5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652 : Int) * 1 * 5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH1)) = N3.frac (5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652) (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652 : Int) * 5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 = (5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652 : Int) * 5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F03LogY ^ 2) * q11EdgeS004G035082F03LogH1)) = q11EdgeS004G035082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 0 5 q11EdgeS004G035082F03LogH1 q11EdgeS004G035082F03LogH0 q11EdgeS004G035082F03LogH1_exact hBridge32
theorem q11EdgeS004G035082F03LogP0_exact : (q11EdgeS004G035082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F03LogP0 := by
  have hBridge1 : q11EdgeS004G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082F03LogP1_exact : (q11EdgeS004G035082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F03LogP1 := by
  have hBridge1 : q11EdgeS004G035082F03LogP1 = N3.frac (3593419904692592668849) (1080698480858175908442289) := rfl
  have hBridge2 : q11EdgeS004G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt4 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge8 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge10 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3593419904692592668849 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1 * 1080698480858175908442289 := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogP0 * (q11EdgeS004G035082F03LogY ^ 2)) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3593419904692592668849 : Int) * 1080698480858175908442289 = (3593419904692592668849 : Int) * 1080698480858175908442289 := rfl
  have hBridge19 : (q11EdgeS004G035082F03LogP0 * (q11EdgeS004G035082F03LogY ^ 2)) = q11EdgeS004G035082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 0 q11EdgeS004G035082F03LogP0 q11EdgeS004G035082F03LogP1 q11EdgeS004G035082F03LogP0_exact hBridge19
theorem q11EdgeS004G035082F03LogP2_exact : (q11EdgeS004G035082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F03LogP2 := by
  have hBridge1 : q11EdgeS004G035082F03LogP2 = N3.frac (12912666611440921779692639345935380574984801) (1167909206529169200388867669872187992542443559521) := rfl
  have hBridge2 : q11EdgeS004G035082F03LogP1 = N3.frac (3593419904692592668849) (1080698480858175908442289) := rfl
  have hBridge3 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt4 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge8 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge10 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge9.trans hBridge8
  have hInt11 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1167909206529169200388867669872187992542443559521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3593419904692592668849 : Int) * (3593419904692592668849 : Int) * (1167909206529169200388867669872187992542443559521 : Int) = (12912666611440921779692639345935380574984801 : Int) * 1080698480858175908442289 * 1080698480858175908442289 := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogP1 * (q11EdgeS004G035082F03LogY ^ 2)) = N3.frac (12912666611440921779692639345935380574984801) (1167909206529169200388867669872187992542443559521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1167909206529169200388867669872187992542443559521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1167909206529169200388867669872187992542443559521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12912666611440921779692639345935380574984801 : Int) * 1167909206529169200388867669872187992542443559521 = (12912666611440921779692639345935380574984801 : Int) * 1167909206529169200388867669872187992542443559521 := rfl
  have hBridge19 : (q11EdgeS004G035082F03LogP1 * (q11EdgeS004G035082F03LogY ^ 2)) = q11EdgeS004G035082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 1 q11EdgeS004G035082F03LogP1 q11EdgeS004G035082F03LogP2 q11EdgeS004G035082F03LogP1_exact hBridge19
theorem q11EdgeS004G035082F03LogP3_exact : (q11EdgeS004G035082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F03LogP3 := by
  have hBridge1 : q11EdgeS004G035082F03LogP3 = N3.frac (46400633224211260673629874520867713951487559403602339492201164049) (1262157705276350774814347401827945539970071157547043113344291039564983569) := rfl
  have hBridge2 : q11EdgeS004G035082F03LogP2 = N3.frac (12912666611440921779692639345935380574984801) (1167909206529169200388867669872187992542443559521) := rfl
  have hBridge3 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt4 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge8 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge10 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge9.trans hBridge8
  have hInt11 : (1167909206529169200388867669872187992542443559521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1262157705276350774814347401827945539970071157547043113344291039564983569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12912666611440921779692639345935380574984801 : Int) * (3593419904692592668849 : Int) * (1262157705276350774814347401827945539970071157547043113344291039564983569 : Int) = (46400633224211260673629874520867713951487559403602339492201164049 : Int) * 1167909206529169200388867669872187992542443559521 * 1080698480858175908442289 := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogP2 * (q11EdgeS004G035082F03LogY ^ 2)) = N3.frac (46400633224211260673629874520867713951487559403602339492201164049) (1262157705276350774814347401827945539970071157547043113344291039564983569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1262157705276350774814347401827945539970071157547043113344291039564983569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1262157705276350774814347401827945539970071157547043113344291039564983569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46400633224211260673629874520867713951487559403602339492201164049 : Int) * 1262157705276350774814347401827945539970071157547043113344291039564983569 = (46400633224211260673629874520867713951487559403602339492201164049 : Int) * 1262157705276350774814347401827945539970071157547043113344291039564983569 := rfl
  have hBridge19 : (q11EdgeS004G035082F03LogP2 * (q11EdgeS004G035082F03LogY ^ 2)) = q11EdgeS004G035082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 2 q11EdgeS004G035082F03LogP2 q11EdgeS004G035082F03LogP3 q11EdgeS004G035082F03LogP2_exact hBridge19
theorem q11EdgeS004G035082F03LogP4_exact : (q11EdgeS004G035082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F03LogP4 := by
  have hBridge1 : q11EdgeS004G035082F03LogP4 = N3.frac (166736959018221177206594095865256659015078641518225296513203286719249586926281381009601) (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441) := rfl
  have hBridge2 : q11EdgeS004G035082F03LogP3 = N3.frac (46400633224211260673629874520867713951487559403602339492201164049) (1262157705276350774814347401827945539970071157547043113344291039564983569) := rfl
  have hBridge3 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt4 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge8 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge10 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge9.trans hBridge8
  have hInt11 : (1262157705276350774814347401827945539970071157547043113344291039564983569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46400633224211260673629874520867713951487559403602339492201164049 : Int) * (3593419904692592668849 : Int) * (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 : Int) = (166736959018221177206594095865256659015078641518225296513203286719249586926281381009601 : Int) * 1262157705276350774814347401827945539970071157547043113344291039564983569 * 1080698480858175908442289 := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogP3 * (q11EdgeS004G035082F03LogY ^ 2)) = N3.frac (166736959018221177206594095865256659015078641518225296513203286719249586926281381009601) (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166736959018221177206594095865256659015078641518225296513203286719249586926281381009601 : Int) * 1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 = (166736959018221177206594095865256659015078641518225296513203286719249586926281381009601 : Int) * 1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 := rfl
  have hBridge19 : (q11EdgeS004G035082F03LogP3 * (q11EdgeS004G035082F03LogY ^ 2)) = q11EdgeS004G035082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 3 q11EdgeS004G035082F03LogP3 q11EdgeS004G035082F03LogP4 q11EdgeS004G035082F03LogP3_exact hBridge19
theorem q11EdgeS004G035082F03LogP5_exact : (q11EdgeS004G035082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F03LogP5 := by
  have hBridge1 : q11EdgeS004G035082F03LogP5 = N3.frac (599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249) (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449) := rfl
  have hBridge2 : q11EdgeS004G035082F03LogP4 = N3.frac (166736959018221177206594095865256659015078641518225296513203286719249586926281381009601) (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441) := rfl
  have hBridge3 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt4 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge8 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge10 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge9.trans hBridge8
  have hInt11 : (1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166736959018221177206594095865256659015078641518225296513203286719249586926281381009601 : Int) * (3593419904692592668849 : Int) * (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 : Int) = (599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249 : Int) * 1364011914695593597611654705759187987401436066998376334466010621845205635296151958929812669749441 * 1080698480858175908442289 := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogP4 * (q11EdgeS004G035082F03LogY ^ 2)) = N3.frac (599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249) (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249 : Int) * 1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 = (599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249 : Int) * 1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 := rfl
  have hBridge19 : (q11EdgeS004G035082F03LogP4 * (q11EdgeS004G035082F03LogY ^ 2)) = q11EdgeS004G035082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 4 q11EdgeS004G035082F03LogP4 q11EdgeS004G035082F03LogP5 q11EdgeS004G035082F03LogP4_exact hBridge19
theorem q11EdgeS004G035082F03LogP6_exact : (q11EdgeS004G035082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F03LogP6 := by
  have hBridge1 : q11EdgeS004G035082F03LogP6 = N3.frac (2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401) (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761) := rfl
  have hBridge2 : q11EdgeS004G035082F03LogP5 = N3.frac (599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249) (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449) := rfl
  have hBridge3 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hInt4 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge8 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge10 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge9.trans hBridge8
  have hInt11 : (1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (599155907383989072290682488073182952070088891918494031309571484681314163919641324016321888790880982682619249 : Int) * (3593419904692592668849 : Int) * (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 : Int) = (2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401 : Int) * 1474085604083979827656643915766969509210416236008768920185463492684693756486277125306757190373033319444918578558238510449 * 1080698480858175908442289 := rfl
  have hBridge15 : (q11EdgeS004G035082F03LogP5 * (q11EdgeS004G035082F03LogY ^ 2)) = N3.frac (2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401) (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401 : Int) * 1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 = (2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401 : Int) * 1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 := rfl
  have hBridge19 : (q11EdgeS004G035082F03LogP5 * (q11EdgeS004G035082F03LogY ^ 2)) = q11EdgeS004G035082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03LogY ^ 2) 5 q11EdgeS004G035082F03LogP5 q11EdgeS004G035082F03LogP6 q11EdgeS004G035082F03LogP5_exact hBridge19
def q11EdgeS004G035082F03LogPositive : QI := ⟨((920918128049 : Rat) / 274877906944), ((1841836256099 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082F03LogPositive_exact : logPos q11EdgeS004G035082F03LogArgument q11EdgeS004G035082F03LogK = q11EdgeS004G035082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082F03LogArgument q11EdgeS004G035082F03LogK q11EdgeS004G035082F03LogDown q11EdgeS004G035082F03LogUp q11EdgeS004G035082F03LogY q11EdgeS004G035082F03LogH0 q11EdgeS004G035082F03LogP6 q11EdgeS004G035082F03LogPositive
    q11EdgeS004G035082F03LogDown_exact q11EdgeS004G035082F03LogUp_exact q11EdgeS004G035082F03LogY_exact q11EdgeS004G035082F03LogH0_exact q11EdgeS004G035082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F03LogDown = N3.frac (489810673095) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G035082F03LogUp = N3.frac (979621346191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082F03LogY = N3.frac (-59945140793) (1039566486983) := rfl
  have hBridge7 : q11EdgeS004G035082F03LogH0 = N3.frac (5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652) (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785) := rfl
  have hBridge8 : q11EdgeS004G035082F03LogP6 = N3.frac (2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401) (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (489810673095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489810673094 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1039566486983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039566486982 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-59945140793 : Int) * 1 < (0 : Int) * 1039566486983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59945140792 rfl
  have hBridge16 : q11EdgeS004G035082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082F03LogY) = N3.frac (59945140793) (1039566486983) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59945140793) (1039566486983))
  have hInt18 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-59945140793 : Int) * (5113379134472870801828552521000276681319669003595064049611643374531041677128101594731555553706712168302034405337447933588652 : Int) * (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 : Int) = (-306522232143964720054511382718756674853662351460664137613822699058368923684394897992990924706849933957991764176283347054278657887081036 : Int) * 1039566486983 * 5107706618150990102830271168132549349414092257770384308442631002152463866224950239187913664642560451876642874704296438705785 := rfl
  have hBridge22 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0) = N3.frac (-306522232143964720054511382718756674853662351460664137613822699058368923684394897992990924706849933957991764176283347054278657887081036) (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-306522232143964720054511382718756674853662351460664137613822699058368923684394897992990924706849933957991764176283347054278657887081036 : Int) * (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 : Int) = (-613044464287929440109022765437513349707324702921328275227645398116737847368789795985981849413699867915983528352566694108557315774162072 : Int) * 1 * 5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) = N3.frac (-613044464287929440109022765437513349707324702921328275227645398116737847368789795985981849413699867915983528352566694108557315774162072) (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1656073151432732923248520292336852814277698538237088283469889211650919725539693376260272492786564400463999741922139856675201900573647783107043335101815985063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59945140793 : Int) * (2153018763607777892239554583816073606932408819669692512771512247690238494599936487290893743423318553461136161660207113190610074401 : Int) * (1656073151432732923248520292336852814277698538237088283469889211650919725539693376260272492786564400463999741922139856675201900573647783107043335101815985063 : Int) = (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993 : Int) * 1039566486983 * 1593042072988463544505666786268235241450466782257618332369605065290261720075656715068344307777522895172185010173444540683957675297082815239977761 := rfl
  have hBridge32 : ((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) = N3.frac (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993) (1656073151432732923248520292336852814277698538237088283469889211650919725539693376260272492786564400463999741922139856675201900573647783107043335101815985063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1039566486983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-59945140793 : Int) * (-59945140793 : Int) * (1080698480858175908442289 : Int) = (3593419904692592668849 : Int) * 1039566486983 * 1039566486983 := rfl
  have hBridge37 : (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) = N3.frac (3593419904692592668849) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082F03LogY ^ 2) = (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogY) := pow_two q11EdgeS004G035082F03LogY
  have hBridge39 : (q11EdgeS004G035082F03LogY ^ 2) = N3.frac (3593419904692592668849) (1080698480858175908442289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1080698480858175908442289 - (3593419904692592668849 : Int) * 1) * (1080698480858175908442289 : Int) = (1077105060953483315773440 : Int) * 1 * 1080698480858175908442289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2)) = N3.frac (1077105060953483315773440) (1080698480858175908442289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1656073151432732923248520292336852814277698538237088283469889211650919725539693376260272492786564400463999741922139856675201900573647783107043335101815985063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1080698480858175908442289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1650566558861917289598886546436684250908272574187320742378908563515560769399115390564063173411675832954551149222277429257206123338832376903413651458207252480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1077105060953483315773440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993 : Int) * 1080698480858175908442289 * (1650566558861917289598886546436684250908272574187320742378908563515560769399115390564063173411675832954551149222277429257206123338832376903413651458207252480 : Int) = (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993 : Int) * 1656073151432732923248520292336852814277698538237088283469889211650919725539693376260272492786564400463999741922139856675201900573647783107043335101815985063 * (1077105060953483315773440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))) = N3.frac (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993) (1650566558861917289598886546436684250908272574187320742378908563515560769399115390564063173411675832954551149222277429257206123338832376903413651458207252480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1650566558861917289598886546436684250908272574187320742378908563515560769399115390564063173411675832954551149222277429257206123338832376903413651458207252480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993 : Int) * (825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 : Int) = (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993 : Int) * 1 * 1650566558861917289598886546436684250908272574187320742378908563515560769399115390564063173411675832954551149222277429257206123338832376903413651458207252480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2)))) = N3.frac (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993) (825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G035082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G035082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G035082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((979621346191 : Int) * 549755813888 - (489810673095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G035082F03LogUp - q11EdgeS004G035082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (979621346190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (489810673095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (979621346190 : Int) = (1 : Int) * 1099511627776 * (489810673095 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082F03LogUp - q11EdgeS004G035082F03LogDown) / q11EdgeS004G035082F03LogDown) = N3.frac (1) (979621346190) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-613044464287929440109022765437513349707324702921328275227645398116737847368789795985981849413699867915983528352566694108557315774162072 : Int) * 825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 - (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993 : Int) * 5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655) * (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) = (-22010443169134888659896068562350680378104291294139716903677085918441470418455727334733965433616325965915706793497106790462955976237755555677687930266568770639 : Int) * 5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 * 825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) = N3.frac (-22010443169134888659896068562350680378104291294139716903677085918441470418455727334733965433616325965915706793497106790462955976237755555677687930266568770639) (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22010443169134888659896068562350680378104291294139716903677085918441470418455727334733965433616325965915706793497106790462955976237755555677687930266568770639 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440) * (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 : Int) = (12182215991369799575417315880969864603945649435068429623253985424690594602237726774939470038339481816448395705887830164123506975982877660690304837791096091621414631627094573 : Int) * 190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) + ((q11EdgeS004G035082F03LogK : Rat) * L2.lo)) = N3.frac (12182215991369799575417315880969864603945649435068429623253985424690594602237726774939470038339481816448395705887830164123506975982877660690304837791096091621414631627094573) (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-613044464287929440109022765437513349707324702921328275227645398116737847368789795985981849413699867915983528352566694108557315774162072 : Int) * 825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 + (129063012914439030380172881610463051584014587529734665433106252327315235610541562939510480596313648486516904664464724025751208355532150139993 : Int) * 5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655) * (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) = (-22010443169134829032784102091518644738232987260209885088937647181026040323367152115095113363414247912073671296591506019653000993535255658619427674413204093873 : Int) * 5309800625571044204262466923764826067666290057764217299785533818701401572769317586176564987145568147343610662928023683722010699569296655 * 825283279430958644799443273218342125454136287093660371189454281757780384699557695282031586705837916477275574611138714628603061669416188451706825729103626240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) = N3.frac (-22010443169134829032784102091518644738232987260209885088937647181026040323367152115095113363414247912073671296591506019653000993535255658619427674413204093873) (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (979621346190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22010443169134829032784102091518644738232987260209885088937647181026040323367152115095113363414247912073671296591506019653000993535255658619427674413204093873 : Int) * 979621346190 + (1 : Int) * 190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440) * (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) = (-22010443168940222781817847361433288883403319819947442432171803860009581267877236271302838733570057974568315558273169020640028267574726732667323478838188030897 : Int) * 190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 * 979621346190 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) + ((q11EdgeS004G035082F03LogUp - q11EdgeS004G035082F03LogDown) / q11EdgeS004G035082F03LogDown)) = N3.frac (-22010443168940222781817847361433288883403319819947442432171803860009581267877236271302838733570057974568315558273169020640028267574726732667323478838188030897) (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22010443168940222781817847361433288883403319819947442432171803860009581267877236271302838733570057974568315558273169020640028267574726732667323478838188030897 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440) * (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 : Int) = (12182215991373512532399574170090732308898734923478606084023730478363863242361138158737332340058656337501674394659443868105939932627677733139157395691649917713251968810419667 : Int) * 190640437548551446948671396113437030979905482318635545744763939086047268865597827610149296529048558706250657735173043079207307245635139532344276743422937661440 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) + ((q11EdgeS004G035082F03LogUp - q11EdgeS004G035082F03LogDown) / q11EdgeS004G035082F03LogDown)) + ((q11EdgeS004G035082F03LogK : Rat) * L2.hi)) = N3.frac (12182215991373512532399574170090732308898734923478606084023730478363863242361138158737332340058656337501674394659443868105939932627677733139157395691649917713251968810419667) (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3683672512196 : Int) * 3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 ≤ (12182215991369799575417315880969864603945649435068429623253985424690594602237726774939470038339481816448395705887830164123506975982877660690304837791096091621414631627094573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3164440123591056333083141541140184424661691070901845595445839035927481339068251624960009981830556478490769271870972565098319784802606392196175750198951960130165384725659648 rfl
  have hInt115 : (12182215991369799575417315880969864603945649435068429623253985424690594602237726774939470038339481816448395705887830164123506975982877660690304837791096091621414631627094573 : Int) * 1099511627776 < ((3683672512196 : Int)+1) * 3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471737655579007581190528581262713047336628217707383411221563977035761551587224518116873268006337722907139086420139249003992441409611692756069518497316839869834615274340351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) + ((q11EdgeS004G035082F03LogK : Rat) * L2.lo))) = N3.frac (3683672512196) 1099511627776 := root129_rdn_cert (3683672512196 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3683672512198 : Int)-1) * 3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 < (12182215991373512532399574170090732308898734923478606084023730478363863242361138158737332340058656337501674394659443868105939932627677733139157395691649917713251968810419667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3610701719846068642563553701253610028220474526633606485598526583590234574089027794238747606309295390140738481573334620308570662910994747903156939643574233181310412853870591 rfl
  have hInt119 : (12182215991373512532399574170090732308898734923478606084023730478363863242361138158737332340058656337501674394659443868105939932627677733139157395691649917713251968810419667 : Int) * 1099511627776 ≤ (3683672512198 : Int) * 3636177779170063914273670122402897471998319288609229006667403012963242890655476143076883249836894201397908358291111814102312226212218084952245268696268800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25476059323995271710116421149287443777844761975622521068876429373008316566448348838135643527598811257169876717777193793741563301223337049088329052694566818689587146129408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) + ((q11EdgeS004G035082F03LogUp - q11EdgeS004G035082F03LogDown) / q11EdgeS004G035082F03LogDown)) + ((q11EdgeS004G035082F03LogK : Rat) * L2.hi))) = N3.frac (3683672512198) 1099511627776 := root129_rup_cert (3683672512198 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082F03LogPositive.lo = N3.frac (920918128049) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G035082F03LogPositive.hi = N3.frac (1841836256099) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3683672512196 : Int) * 274877906944 = (920918128049 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) + ((q11EdgeS004G035082F03LogK : Rat) * L2.lo))) = q11EdgeS004G035082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3683672512198 : Int) * 549755813888 = (1841836256099 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082F03LogY * q11EdgeS004G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F03LogY) * q11EdgeS004G035082F03LogP6) / ((1 : Rat) - (q11EdgeS004G035082F03LogY ^ 2))))) + ((q11EdgeS004G035082F03LogUp - q11EdgeS004G035082F03LogDown) / q11EdgeS004G035082F03LogDown)) + ((q11EdgeS004G035082F03LogK : Rat) * L2.hi))) = q11EdgeS004G035082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082F03LogValue : QI := ⟨((920918128049 : Rat) / 274877906944), ((1841836256099 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082F03LogValue_exact : logI q11EdgeS004G035082F03LogArgument = q11EdgeS004G035082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082F03LogArgument q11EdgeS004G035082F03LogK q11EdgeS004G035082F03LogPositive q11EdgeS004G035082F03LogValue q11EdgeS004G035082F03LogK_exact q11EdgeS004G035082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F03LogArgument = N3.frac (31684315949171430051078071845242213241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (31684315949171430051078071845242213241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31684315949171430051078071845242213240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F03LogPositive.lo = N3.frac (920918128049) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G035082F03LogPositive.hi = N3.frac (1841836256099) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G035082F03LogValue.lo = N3.frac (920918128049) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G035082F03LogValue.hi = N3.frac (1841836256099) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (920918128049 : Int) * 274877906944 = (920918128049 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G035082F03LogPositive.lo = q11EdgeS004G035082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1841836256099 : Int) * 549755813888 = (1841836256099 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G035082F03LogPositive.hi = q11EdgeS004G035082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082F03AtanMagnitude : Rat := ((5528661928193747829 : Rat) / 1057456019375000000)
def q11EdgeS004G035082F03AtanReduced : Rat := ((1057456019375000000 : Rat) / 5528661928193747829)
def q11EdgeS004G035082F03AtanRatio : Rat := ((-1298837850693747829 : Rat) / 23172103732149991316)
def q11EdgeS004G035082F03AtanDown : Rat := ((-61629592891 : Rat) / 1099511627776)
def q11EdgeS004G035082F03AtanUp : Rat := ((-30814796445 : Rat) / 549755813888)
def q11EdgeS004G035082F03AtanIndex : Nat := 1
theorem q11EdgeS004G035082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082F03AtanArgument = q11EdgeS004G035082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082F03AtanArgument = N3.frac (5528661928193747829) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (5528661928193747829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5528661928193747829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082F03AtanMagnitude = N3.frac (5528661928193747829) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5528661928193747829 : Int) * 1057456019375000000 = (5528661928193747829 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082F03AtanArgument = q11EdgeS004G035082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082F03AtanMagnitude = q11EdgeS004G035082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G035082F03AtanMagnitude = N3.frac (5528661928193747829) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (1 : Int) * 1057456019375000000 < (5528661928193747829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4471205908818747828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1057456019375000000 * (5528661928193747829 : Int) = (1057456019375000000 : Int) * 1 * (5528661928193747829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082F03AtanMagnitude) = N3.frac (1057456019375000000) (5528661928193747829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082F03AtanReduced = N3.frac (1057456019375000000) (5528661928193747829) := rfl
  have hInt14 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057456019375000000 : Int) * 5528661928193747829 = (1057456019375000000 : Int) * 5528661928193747829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082F03AtanMagnitude) = q11EdgeS004G035082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082F03AtanIndex_exact : atIdx q11EdgeS004G035082F03AtanReduced = q11EdgeS004G035082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G035082F03AtanReduced = N3.frac (1057456019375000000) (5528661928193747829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5528661928193747829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5528661928193747828 rfl
  have hInt12 : (1 : Int) * 5528661928193747829 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2930986226806252171 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5528661928193747829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5528661928193747828 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1057456019375000000 : Int) * 8 < (3 : Int) * 5528661928193747829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8126337629581243486 rfl
  have hBridge25 : q11EdgeS004G035082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G035082F03AtanIndex]
theorem q11EdgeS004G035082F03AtanRatio_exact : (q11EdgeS004G035082F03AtanReduced - (q11EdgeS004G035082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082F03AtanReduced * ((q11EdgeS004G035082F03AtanIndex : Rat) / 4)) = q11EdgeS004G035082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G035082F03AtanReduced = N3.frac (1057456019375000000) (5528661928193747829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G035082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G035082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22114647712774991316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1057456019375000000 : Int) * 4 - (1 : Int) * 5528661928193747829) * (22114647712774991316 : Int) = (-1298837850693747829 : Int) * 5528661928193747829 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082F03AtanReduced - ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1298837850693747829) (22114647712774991316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057456019375000000 : Int) * (1 : Int) * (5528661928193747829 : Int) = (264364004843750000 : Int) * 5528661928193747829 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082F03AtanReduced * ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (264364004843750000) (5528661928193747829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5528661928193747829 + (264364004843750000 : Int) * 1) * (5528661928193747829 : Int) = (5793025933037497829 : Int) * 1 * 5528661928193747829 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082F03AtanReduced * ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5793025933037497829) (5528661928193747829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22114647712774991316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5528661928193747829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23172103732149991316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5793025933037497829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1298837850693747829 : Int) * 5528661928193747829 * (23172103732149991316 : Int) = (-1298837850693747829 : Int) * 22114647712774991316 * (5793025933037497829 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082F03AtanReduced - ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F03AtanReduced * ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1298837850693747829) (23172103732149991316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082F03AtanRatio = N3.frac (-1298837850693747829) (23172103732149991316) := rfl
  have hInt35 : (23172103732149991316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23172103732149991316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1298837850693747829 : Int) * 23172103732149991316 = (-1298837850693747829 : Int) * 23172103732149991316 := rfl
  have hBridge38 : ((q11EdgeS004G035082F03AtanReduced - ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F03AtanReduced * ((q11EdgeS004G035082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082F03AtanDown_exact : rdn q11EdgeS004G035082F03AtanRatio = q11EdgeS004G035082F03AtanDown := by
  have hBridge1 : q11EdgeS004G035082F03AtanRatio = N3.frac (-1298837850693747829) (23172103732149991316) := rfl
  have hInt2 : 0 < (23172103732149991316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-61629592891 : Int) * 23172103732149991316 ≤ (-1298837850693747829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7061746624409236252 rfl
  have hInt4 : (-1298837850693747829 : Int) * 1099511627776 < ((-61629592891 : Int)+1) * 23172103732149991316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16110357107740755063 rfl
  have hBridge5 : (rdn q11EdgeS004G035082F03AtanRatio) = N3.frac (-61629592891) 1099511627776 := root129_rdn_cert (-61629592891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61629592891 : Int) * 1099511627776 = (-61629592891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082F03AtanRatio) = q11EdgeS004G035082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082F03AtanUp_exact : rup q11EdgeS004G035082F03AtanRatio = q11EdgeS004G035082F03AtanUp := by
  have hBridge1 : q11EdgeS004G035082F03AtanRatio = N3.frac (-1298837850693747829) (23172103732149991316) := rfl
  have hInt2 : 0 < (23172103732149991316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-61629592890 : Int)-1) * 23172103732149991316 < (-1298837850693747829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7061746624409236251 rfl
  have hInt4 : (-1298837850693747829 : Int) * 1099511627776 ≤ (-61629592890 : Int) * 23172103732149991316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16110357107740755064 rfl
  have hBridge5 : (rup q11EdgeS004G035082F03AtanRatio) = N3.frac (-61629592890) 1099511627776 := root129_rup_cert (-61629592890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F03AtanUp = N3.frac (-30814796445) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61629592890 : Int) * 549755813888 = (-30814796445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082F03AtanRatio) = q11EdgeS004G035082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082F03AtanH0 : Rat := ((8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G035082F03AtanH1 : Rat := ((2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G035082F03AtanH2 : Rat := ((1221683925948163031879947243326851374170824699555893451658709601192243280493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G035082F03AtanH3 : Rat := ((144336006194100603591106896749595012138842742389455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G035082F03AtanH4 : Rat := ((13264000155281727342127007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F03AtanP1 : Rat := ((3798206719910397737881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082F03AtanP2 : Rat := ((14426374287172502571792854086016841982370161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082F03AtanP3 : Rat := ((54794351761481173297094868482681642323030065789728985257193768841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082F03AtanP4 : Rat := ((208120275073591931701337360490987659624974134317133194757445189879025848813935223165921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082F03AtanP5 : Rat := ((790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082F03AtanP6 : Rat := ((3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082F03AtanH6_exact : hsum (-q11EdgeS004G035082F03AtanDown ^ 2) 6 0 = q11EdgeS004G035082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge8 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (-3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082F03AtanH5_exact : hsum (-q11EdgeS004G035082F03AtanDown ^ 2) 5 1 = q11EdgeS004G035082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge8 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (-3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3798206719910397737881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH6)) = q11EdgeS004G035082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F03AtanDown ^ 2) 5 0 q11EdgeS004G035082F03AtanH6 q11EdgeS004G035082F03AtanH5 q11EdgeS004G035082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_174abce1d77d0628 : q11EdgeS004G035082F03AtanH4 = N3.frac (13264000155281727342127007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanH4_exact : hsum (-q11EdgeS004G035082F03AtanDown ^ 2) 4 2 = q11EdgeS004G035082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge8 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (-3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F03AtanH4 = N3.frac (13264000155281727342127007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_174abce1d77d0628
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3798206719910397737881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3798206719910397737881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH5) = N3.frac (-3798206719910397737881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3798206719910397737881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264000155281727342127007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH5)) = N3.frac (13264000155281727342127007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264000155281727342127007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264000155281727342127007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH5)) = q11EdgeS004G035082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F03AtanDown ^ 2) 4 1 q11EdgeS004G035082F03AtanH5 q11EdgeS004G035082F03AtanH4 q11EdgeS004G035082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73bbfdd5bb211a1d : q11EdgeS004G035082F03AtanH3 = N3.frac (144336006194100603591106896749595012138842742389455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanH3_exact : hsum (-q11EdgeS004G035082F03AtanDown ^ 2) 3 3 = q11EdgeS004G035082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge8 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (-3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F03AtanH3 = N3.frac (144336006194100603591106896749595012138842742389455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73bbfdd5bb211a1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F03AtanH4 = N3.frac (13264000155281727342127007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_174abce1d77d0628
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3798206719910397737881 : Int) * (13264000155281727342127007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-50379414522683615865414527045286686727797052167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH4) = N3.frac (-50379414522683615865414527045286686727797052167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-50379414522683615865414527045286686727797052167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144336006194100603591106896749595012138842742389455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH4)) = N3.frac (144336006194100603591106896749595012138842742389455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144336006194100603591106896749595012138842742389455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144336006194100603591106896749595012138842742389455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH4)) = q11EdgeS004G035082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F03AtanDown ^ 2) 3 2 q11EdgeS004G035082F03AtanH4 q11EdgeS004G035082F03AtanH3 q11EdgeS004G035082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ba09f10f2f0fd66 : q11EdgeS004G035082F03AtanH2 = N3.frac (1221683925948163031879947243326851374170824699555893451658709601192243280493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanH2_exact : hsum (-q11EdgeS004G035082F03AtanDown ^ 2) 2 4 = q11EdgeS004G035082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge8 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (-3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F03AtanH2 = N3.frac (1221683925948163031879947243326851374170824699555893451658709601192243280493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ba09f10f2f0fd66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F03AtanH3 = N3.frac (144336006194100603591106896749595012138842742389455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73bbfdd5bb211a1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3798206719910397737881 : Int) * (144336006194100603591106896749595012138842742389455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-548217988651461704255584937598231459524328195782097263912699260708444855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH3) = N3.frac (-548217988651461704255584937598231459524328195782097263912699260708444855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-548217988651461704255584937598231459524328195782097263912699260708444855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221683925948163031879947243326851374170824699555893451658709601192243280493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH3)) = N3.frac (1221683925948163031879947243326851374170824699555893451658709601192243280493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221683925948163031879947243326851374170824699555893451658709601192243280493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221683925948163031879947243326851374170824699555893451658709601192243280493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH3)) = q11EdgeS004G035082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F03AtanDown ^ 2) 2 3 q11EdgeS004G035082F03AtanH3 q11EdgeS004G035082F03AtanH2 q11EdgeS004G035082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec53b4d66038b307 : q11EdgeS004G035082F03AtanH1 = N3.frac (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanH1_exact : hsum (-q11EdgeS004G035082F03AtanDown ^ 2) 1 5 = q11EdgeS004G035082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge8 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (-3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F03AtanH1 = N3.frac (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec53b4d66038b307
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F03AtanH2 = N3.frac (1221683925948163031879947243326851374170824699555893451658709601192243280493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ba09f10f2f0fd66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3798206719910397737881 : Int) * (1221683925948163031879947243326851374170824699555893451658709601192243280493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4640208097142829555982613563260469259580396791375765942682099365830139086828028175631649774455333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH2) = N3.frac (-4640208097142829555982613563260469259580396791375765942682099365830139086828028175631649774455333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4640208097142829555982613563260469259580396791375765942682099365830139086828028175631649774455333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH2)) = N3.frac (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH2)) = q11EdgeS004G035082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F03AtanDown ^ 2) 1 4 q11EdgeS004G035082F03AtanH2 q11EdgeS004G035082F03AtanH1 q11EdgeS004G035082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5ac1747af36344fa : q11EdgeS004G035082F03AtanH0 = N3.frac (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanH0_exact : hsum (-q11EdgeS004G035082F03AtanDown ^ 2) 0 6 = q11EdgeS004G035082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge8 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (-3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F03AtanH0 = N3.frac (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ac1747af36344fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F03AtanH1 = N3.frac (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec53b4d66038b307
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3798206719910397737881 : Int) * (2462424818391508315610267457062572223106543326530558183346150957668833644189811807100889560637289947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9352798492488767641260951856353293914153195964680359333728521372344637203305046455882240948261267187393550641483102382307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH1) = N3.frac (-9352798492488767641260951856353293914153195964680359333728521372344637203305046455882240948261267187393550641483102382307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9352798492488767641260951856353293914153195964680359333728521372344637203305046455882240948261267187393550641483102382307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH1)) = N3.frac (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F03AtanDown ^ 2)) * q11EdgeS004G035082F03AtanH1)) = q11EdgeS004G035082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F03AtanDown ^ 2) 0 5 q11EdgeS004G035082F03AtanH1 q11EdgeS004G035082F03AtanH0 q11EdgeS004G035082F03AtanH1_exact hBridge33
theorem q11EdgeS004G035082F03AtanP0_exact : (q11EdgeS004G035082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d216622cf20457de : q11EdgeS004G035082F03AtanP1 = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanP1_exact : (q11EdgeS004G035082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G035082F03AtanP1 = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d216622cf20457de
  have hBridge2 : q11EdgeS004G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge10 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3798206719910397737881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03AtanP0 * (q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3798206719910397737881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3798206719910397737881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F03AtanP0 * (q11EdgeS004G035082F03AtanDown ^ 2)) = q11EdgeS004G035082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03AtanDown ^ 2) 0 q11EdgeS004G035082F03AtanP0 q11EdgeS004G035082F03AtanP1 q11EdgeS004G035082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8392a1f8cec21384 : q11EdgeS004G035082F03AtanP2 = N3.frac (14426374287172502571792854086016841982370161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanP2_exact : (q11EdgeS004G035082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G035082F03AtanP2 = N3.frac (14426374287172502571792854086016841982370161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8392a1f8cec21384
  have hBridge2 : q11EdgeS004G035082F03AtanP1 = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d216622cf20457de
  have hBridge3 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge10 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3798206719910397737881 : Int) * (3798206719910397737881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14426374287172502571792854086016841982370161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03AtanP1 * (q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (14426374287172502571792854086016841982370161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14426374287172502571792854086016841982370161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14426374287172502571792854086016841982370161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F03AtanP1 * (q11EdgeS004G035082F03AtanDown ^ 2)) = q11EdgeS004G035082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03AtanDown ^ 2) 1 q11EdgeS004G035082F03AtanP1 q11EdgeS004G035082F03AtanP2 q11EdgeS004G035082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87bf1a71d5afdfac : q11EdgeS004G035082F03AtanP3 = N3.frac (54794351761481173297094868482681642323030065789728985257193768841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanP3_exact : (q11EdgeS004G035082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G035082F03AtanP3 = N3.frac (54794351761481173297094868482681642323030065789728985257193768841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87bf1a71d5afdfac
  have hBridge2 : q11EdgeS004G035082F03AtanP2 = N3.frac (14426374287172502571792854086016841982370161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8392a1f8cec21384
  have hBridge3 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge10 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14426374287172502571792854086016841982370161 : Int) * (3798206719910397737881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (54794351761481173297094868482681642323030065789728985257193768841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03AtanP2 * (q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (54794351761481173297094868482681642323030065789728985257193768841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54794351761481173297094868482681642323030065789728985257193768841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (54794351761481173297094868482681642323030065789728985257193768841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F03AtanP2 * (q11EdgeS004G035082F03AtanDown ^ 2)) = q11EdgeS004G035082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03AtanDown ^ 2) 2 q11EdgeS004G035082F03AtanP2 q11EdgeS004G035082F03AtanP3 q11EdgeS004G035082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3758b4370a409e49 : q11EdgeS004G035082F03AtanP4 = N3.frac (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanP4_exact : (q11EdgeS004G035082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G035082F03AtanP4 = N3.frac (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3758b4370a409e49
  have hBridge2 : q11EdgeS004G035082F03AtanP3 = N3.frac (54794351761481173297094868482681642323030065789728985257193768841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87bf1a71d5afdfac
  have hBridge3 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge10 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54794351761481173297094868482681642323030065789728985257193768841 : Int) * (3798206719910397737881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03AtanP3 * (q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F03AtanP3 * (q11EdgeS004G035082F03AtanDown ^ 2)) = q11EdgeS004G035082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03AtanDown ^ 2) 3 q11EdgeS004G035082F03AtanP3 q11EdgeS004G035082F03AtanP4 q11EdgeS004G035082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2a8af2f1571aca74 : q11EdgeS004G035082F03AtanP5 = N3.frac (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanP5_exact : (q11EdgeS004G035082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G035082F03AtanP5 = N3.frac (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a8af2f1571aca74
  have hBridge2 : q11EdgeS004G035082F03AtanP4 = N3.frac (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3758b4370a409e49
  have hBridge3 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge10 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208120275073591931701337360490987659624974134317133194757445189879025848813935223165921 : Int) * (3798206719910397737881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03AtanP4 * (q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F03AtanP4 * (q11EdgeS004G035082F03AtanDown ^ 2)) = q11EdgeS004G035082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03AtanDown ^ 2) 4 q11EdgeS004G035082F03AtanP4 q11EdgeS004G035082F03AtanP5 q11EdgeS004G035082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e3202539753fee4 : q11EdgeS004G035082F03AtanP6 = N3.frac (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanP6_exact : (q11EdgeS004G035082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G035082F03AtanP6 = N3.frac (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e3202539753fee4
  have hBridge2 : q11EdgeS004G035082F03AtanP5 = N3.frac (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a8af2f1571aca74
  have hBridge3 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61629592891 : Int) * (-61629592891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798206719910397737881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F03AtanDown ^ 2) = (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanDown) := pow_two q11EdgeS004G035082F03AtanDown
  have hBridge10 : (q11EdgeS004G035082F03AtanDown ^ 2) = N3.frac (3798206719910397737881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (790483827334117322086378229324785052427088365974606625841118208640899485488476594267698128063120385529953401 : Int) * (3798206719910397737881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F03AtanP5 * (q11EdgeS004G035082F03AtanDown ^ 2)) = N3.frac (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F03AtanP5 * (q11EdgeS004G035082F03AtanDown ^ 2)) = q11EdgeS004G035082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F03AtanDown ^ 2) 5 q11EdgeS004G035082F03AtanP5 q11EdgeS004G035082F03AtanP6 q11EdgeS004G035082F03AtanP5_exact hBridge19
def q11EdgeS004G035082F03AtanSeries : QI := ⟨((-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579 : Rat) / (45045 * 2 ^ 520)), ((-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G035082F03AtanShifted : QI := ⟨((2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082F03AtanPositive : QI := ⟨((20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082F03AtanValue : QI := ⟨((11869664915 : Rat) / 8589934592), ((759658554561 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_692d67656e020d6a : q11EdgeS004G035082F03AtanSeries.lo = N3.frac (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68f5600b0c35e4ca : q11EdgeS004G035082F03AtanSeries.hi = N3.frac (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanSeries_exact : atser q11EdgeS004G035082F03AtanRatio = q11EdgeS004G035082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082F03AtanRatio q11EdgeS004G035082F03AtanDown q11EdgeS004G035082F03AtanUp q11EdgeS004G035082F03AtanH0 q11EdgeS004G035082F03AtanP6 q11EdgeS004G035082F03AtanSeries
    q11EdgeS004G035082F03AtanDown_exact q11EdgeS004G035082F03AtanUp_exact q11EdgeS004G035082F03AtanH0_exact q11EdgeS004G035082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F03AtanDown = N3.frac (-61629592891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082F03AtanUp = N3.frac (-30814796445) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082F03AtanH0 = N3.frac (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ac1747af36344fa
  have hBridge7 : q11EdgeS004G035082F03AtanP6 = N3.frac (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e3202539753fee4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-61629592891 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61629592890 rfl
  have hBridge11 : q11EdgeS004G035082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-61629592891 : Int) * (8938143029078649495516498979134082850638277376188579112624506149040999373085049692935838908167416318738010940244086962165533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-550854116083646743228764361857650629787501794196037787954794352515322961431017835294140310493915802595133509134347207648262718542025903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanH0) = N3.frac (-550854116083646743228764361857650629787501794196037787954794352515322961431017835294140310493915802595133509134347207648262718542025903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082F03AtanDown) = N3.frac (61629592891) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-61629592891) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (61629592891 : Int) * (3002420984960934958919264293798017638620784859027665106722228728587696460048168676467613792387193731963382426403747500637742483281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (185037982990537655056924067764004443251036129592771826633577023963044266224250481780797329971039344742850233058606727661062832113903403955371 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082F03AtanDown) * q11EdgeS004G035082F03AtanP6) = N3.frac (185037982990537655056924067764004443251036129592771826633577023963044266224250481780797329971039344742850233058606727661062832113903403955371) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (185037982990537655056924067764004443251036129592771826633577023963044266224250481780797329971039344742850233058606727661062832113903403955371 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (185037982990537655056924067764004443251036129592771826633577023963044266224250481780797329971039344742850233058606727661062832113903403955371 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082F03AtanDown) * q11EdgeS004G035082F03AtanP6) / (13 : Rat)) = N3.frac (185037982990537655056924067764004443251036129592771826633577023963044266224250481780797329971039344742850233058606727661062832113903403955371) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-550854116083646743228764361857650629787501794196037787954794352515322961431017835294140310493915802595133509134347207648262718542025903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (185037982990537655056924067764004443251036129592771826633577023963044266224250481780797329971039344742850233058606727661062832113903403955371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanH0) - (((-q11EdgeS004G035082F03AtanDown) * q11EdgeS004G035082F03AtanP6) / (13 : Rat))) = N3.frac (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-550854116083646743228764361857650629787501794196037787954794352515322961431017835294140310493915802595133509134347207648262718542025903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (185037982990537655056924067764004443251036129592771826633577023963044266224250481780797329971039344742850233058606727661062832113903403955371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8657242929068690748957999821218690784272254014544775804420004596851827071473688599549835132983116999902484774441562155879972016917990235791743667820866773639549 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanH0) + (((-q11EdgeS004G035082F03AtanDown) * q11EdgeS004G035082F03AtanP6) / (13 : Rat))) = N3.frac (-8657242929068690748957999821218690784272254014544775804420004596851827071473688599549835132983116999902484774441562155879972016917990235791743667820866773639549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30814796445 : Int) * 1099511627776 - (-61629592891 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G035082F03AtanUp - q11EdgeS004G035082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8657242929068690748957999821218690784272254014544775804420004596851827071473688599549835132983116999902484774441562155879972016917990235791743667820866773639549 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanH0) + (((-q11EdgeS004G035082F03AtanDown) * q11EdgeS004G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F03AtanUp - q11EdgeS004G035082F03AtanDown)) = N3.frac (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082F03AtanSeries.lo = N3.frac (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_692d67656e020d6a
  have hBridge53 : q11EdgeS004G035082F03AtanSeries.hi = N3.frac (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68f5600b0c35e4ca
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanH0) - (((-q11EdgeS004G035082F03AtanDown) * q11EdgeS004G035082F03AtanP6) / (13 : Rat))) = q11EdgeS004G035082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082F03AtanDown * q11EdgeS004G035082F03AtanH0) + (((-q11EdgeS004G035082F03AtanDown) * q11EdgeS004G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F03AtanUp - q11EdgeS004G035082F03AtanDown)) = q11EdgeS004G035082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b05251f9ce9297e4 : q11EdgeS004G035082F03AtanShifted.lo = N3.frac (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0285217ec5784bf : q11EdgeS004G035082F03AtanShifted.hi = N3.frac (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanShifted_exact : atanS q11EdgeS004G035082F03AtanReduced = q11EdgeS004G035082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082F03AtanReduced q11EdgeS004G035082F03AtanRatio q11EdgeS004G035082F03AtanIndex q11EdgeS004G035082F03AtanSeries q11EdgeS004G035082F03AtanShifted
    q11EdgeS004G035082F03AtanIndex_exact q11EdgeS004G035082F03AtanRatio_exact q11EdgeS004G035082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082F03AtanSeries.lo = N3.frac (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_692d67656e020d6a
  have hBridge9 : q11EdgeS004G035082F03AtanSeries.hi = N3.frac (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68f5600b0c35e4ca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8657242929068692031271221945644640328756043619095567534100382674760585642162464663446600067038955740827981473744221223832087113062612926957170217171456184360579 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G035082F03AtanSeries.lo) = N3.frac (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8657242928928071585509015951156106737056220838302330201083660971361376346227363729574698790624797811489989778600667751767608255589664781727270127009244932661629 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G035082F03AtanSeries.hi) = N3.frac (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082F03AtanShifted.lo = N3.frac (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b05251f9ce9297e4
  have hBridge21 : q11EdgeS004G035082F03AtanShifted.hi = N3.frac (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0285217ec5784bf
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G035082F03AtanSeries.lo) = q11EdgeS004G035082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G035082F03AtanSeries.hi) = q11EdgeS004G035082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fbe02fc1fc79180c : q11EdgeS004G035082F03AtanPositive.lo = N3.frac (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b597861e5f4ef00b : q11EdgeS004G035082F03AtanPositive.hi = N3.frac (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F03AtanPositive_exact : atanP q11EdgeS004G035082F03AtanMagnitude = q11EdgeS004G035082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082F03AtanMagnitude q11EdgeS004G035082F03AtanReduced q11EdgeS004G035082F03AtanShifted q11EdgeS004G035082F03AtanPositive
    q11EdgeS004G035082F03AtanReduced_exact q11EdgeS004G035082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F03AtanMagnitude = N3.frac (5528661928193747829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (1 : Int) * 1057456019375000000 < (5528661928193747829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4471205908818747828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082F03AtanShifted.lo = N3.frac (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b05251f9ce9297e4
  have hBridge24 : q11EdgeS004G035082F03AtanShifted.hi = N3.frac (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0285217ec5784bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2786588423191667952968577787431715725425073894065645238049653635443893946991981619402175481925130281739768895090218189773617504753064959131540615657396344282015622979022379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F03AtanShifted.hi) = N3.frac (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2786588423178257342190586415791594560501293214144699241718570011892128077078758873469509268974394679722761792681127318678586608583442785776420695869831257162008356256879847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F03AtanShifted.lo) = N3.frac (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082F03AtanPositive.lo = N3.frac (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe02fc1fc79180c
  have hBridge46 : q11EdgeS004G035082F03AtanPositive.hi = N3.frac (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b597861e5f4ef00b
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F03AtanShifted.hi) = q11EdgeS004G035082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F03AtanShifted.lo) = q11EdgeS004G035082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082F03AtanValue_exact : atanI q11EdgeS004G035082F03AtanArgument = q11EdgeS004G035082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082F03AtanArgument q11EdgeS004G035082F03AtanMagnitude q11EdgeS004G035082F03AtanPositive q11EdgeS004G035082F03AtanValue
    q11EdgeS004G035082F03AtanMagnitude_exact q11EdgeS004G035082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F03AtanArgument = N3.frac (5528661928193747829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (5528661928193747829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5528661928193747829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F03AtanPositive.lo = N3.frac (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe02fc1fc79180c
  have hBridge10 : q11EdgeS004G035082F03AtanPositive.hi = N3.frac (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b597861e5f4ef00b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1519317109120 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7626719905044570381251625197526401705494068719970498199923751866241076764611476162432731627150667878235349077597101428545722277346954581221100230069483536072957197164899991552 rfl
  have hInt13 : (20374784555268828977004390840433682731504358919866281319838128691228723207192720033206430465774757069746907930907634904636611710706667136275563156321218599861469296753123632877 : Int) * 1099511627776 < ((1519317109120 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7118268088223600672222787791833518675665795376430487144303734101347957921293380370038958503731367397650819991055492911315296854763986171787618122456860655927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G035082F03AtanPositive.lo) = N3.frac (1519317109120) 1099511627776 := root129_rdn_cert (1519317109120 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1519317109122 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7626854478817490865569109548862214507719597180463594290638702021389661232521020251640663813991895690141720211070990288952801862156738675308519232206136461213317128443444330495 rfl
  have hInt17 : (20374784555282239587856107152040144751695511664734026918075011635262494003827080208977041852155016954426273483971135952111073452219552281329988171769338390746520155237897885971 : Int) * 1099511627776 ≤ (1519317109122 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7118133514450680187905303440497705873440266915937391053588783946199373453383836280831026316890139585744448857581604050908217269954202077700199120320207730786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G035082F03AtanPositive.hi) = N3.frac (1519317109122) 1099511627776 := root129_rup_cert (1519317109122 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082F03AtanValue.lo = N3.frac (11869664915) (8589934592) := rfl
  have hBridge20 : q11EdgeS004G035082F03AtanValue.hi = N3.frac (759658554561) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1519317109120 : Int) * 8589934592 = (11869664915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082F03AtanPositive.lo) = q11EdgeS004G035082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1519317109122 : Int) * 549755813888 = (759658554561 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082F03AtanPositive.hi) = q11EdgeS004G035082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082F03 : EV := ⟨⟨((677141340245 : Rat) / 137438953472), ((338570670123 : Rat) / 68719476736)⟩, ⟨((920918128049 : Rat) / 549755813888), ((1841836256099 : Rat) / 1099511627776)⟩, ⟨((11869664915 : Rat) / 8589934592), ((759658554561 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G035082F03AtU_exact : edge q11EdgeS004G035082F03U q11EdgeS004G035082Y = q11EdgeS004G035082F03 := by
  refine q11Edge082_exact q11EdgeS004G035082F03U q11EdgeS004G035082Y q11EdgeS004G035082F03LogArgument q11EdgeS004G035082F03AtanArgument q11EdgeS004G035082F03LogValue q11EdgeS004G035082F03AtanValue q11EdgeS004G035082F03
    q11EdgeS004G035082F03LogArgument_exact q11EdgeS004G035082F03AtanArgument_exact q11EdgeS004G035082F03LogValue_exact q11EdgeS004G035082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F03U = N3.frac (5528661928193747829) (1054187765894605000) := rfl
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
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (5528661928193747829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5528661928193747829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082F03LogValue.lo = N3.frac (920918128049) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G035082F03LogValue.hi = N3.frac (1841836256099) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (920918128049 : Int) * (549755813888 : Int) = (920918128049 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.lo) = N3.frac (920918128049) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1841836256099 : Int) * (1099511627776 : Int) = (1841836256099 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.hi) = N3.frac (1841836256099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082F03AtanValue.lo = N3.frac (11869664915) (8589934592) := rfl
  have hBridge37 : q11EdgeS004G035082F03AtanValue.hi = N3.frac (759658554561) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((920918128049 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (371162314161 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.lo) - (1 : Rat)) = N3.frac (371162314161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5528661928193747829 : Int) * (371162314161 : Int) * (579545853230160980203274240000 : Int) = (2052030955482207854983309706469 : Int) * 1054187765894605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.lo) - (1 : Rat))) = N3.frac (2052030955482207854983309706469) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (226385098918031632891904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (11869664915 : Int) * (226385098918031632891904 : Int) = (313791215308274943203125 : Int) * 210837553178921 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.lo) = N3.frac (313791215308274943203125) (226385098918031632891904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (226385098918031632891904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2052030955482207854983309706469 : Int) * 226385098918031632891904 + (313791215308274943203125 : Int) * 579545853230160980203274240000) * (579545853230160980203274240000 : Int) = (2855336466671391709583309706469 : Int) * 579545853230160980203274240000 * 226385098918031632891904 := rfl
  have hBridge57 : ((q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.lo)) = N3.frac (2855336466671391709583309706469) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1841836256099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (742324628323 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.hi) - (1 : Rat)) = N3.frac (742324628323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5528661928193747829 : Int) * (742324628323 : Int) * (1159091706460321960406548480000 : Int) = (4104061910969944371894813160767 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.hi) - (1 : Rat))) = N3.frac (4104061910969944371894813160767) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (759658554561 : Int) * (14488646330754024505081856 : Int) = (20082637779756032765484375 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.hi) = N3.frac (20082637779756032765484375) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4104061910969944371894813160767 : Int) * 14488646330754024505081856 + (20082637779756032765484375 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (5710672933350426993133563160767 : Int) * 1159091706460321960406548480000 * 14488646330754024505081856 := rfl
  have hBridge77 : ((q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.hi)) = N3.frac (5710672933350426993133563160767) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (579545853230160980203274240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5417130721960 : Int) * 579545853230160980203274240000 ≤ (2855336466671391709583309706469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408122359672062754200636882944 rfl
  have hInt80 : (2855336466671391709583309706469 : Int) * 1099511627776 < ((5417130721960 : Int)+1) * 579545853230160980203274240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171423493558098226002637357055 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.lo))) = N3.frac (5417130721960) 1099511627776 := root129_rdn_cert (5417130721960 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5417130721968 : Int)-1) * 1159091706460321960406548480000 < (5710672933350426993133563160767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106801228542449576845290504191 rfl
  have hInt84 : (5710672933350426993133563160767 : Int) * 1099511627776 ≤ (5417130721968 : Int) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52290477917872383561257975808 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.hi))) = N3.frac (5417130721968) 1099511627776 := root129_rup_cert (5417130721968 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082F03.g.lo = N3.frac (677141340245) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5417130721960 : Int) * 137438953472 = (677141340245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.lo))) = q11EdgeS004G035082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082F03.g.hi = N3.frac (338570670123) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5417130721968 : Int) * 68719476736 = (338570670123 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F03AtanValue.hi))) = q11EdgeS004G035082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082F03.l.lo = N3.frac (920918128049) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (920918128049 : Int) * 549755813888 = (920918128049 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.lo) = q11EdgeS004G035082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082F03.l.hi = N3.frac (1841836256099) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1841836256099 : Int) * 1099511627776 = (1841836256099 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F03LogValue.hi) = q11EdgeS004G035082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082F03.a.lo = N3.frac (11869664915) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11869664915 : Int) * 8589934592 = (11869664915 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS004G035082F03AtanValue.lo = q11EdgeS004G035082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082F03.a.hi = N3.frac (759658554561) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (759658554561 : Int) * 549755813888 = (759658554561 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G035082F03AtanValue.hi = q11EdgeS004G035082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082F03_exact : edge (q11EdgeS004G035082X + frequencyEdge 3) q11EdgeS004G035082Y = q11EdgeS004G035082F03 := by
  rw [q11EdgeS004G035082F03U_exact]
  exact q11EdgeS004G035082F03AtU_exact

end Li2Lean.P0.Q11Data
end
