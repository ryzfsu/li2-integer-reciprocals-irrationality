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
def q11EdgeS004G035082P08U : Rat := ((521270040194374079 : Rat) / 1054187765894605000)
def q11EdgeS004G035082P08LogArgument : Rat := ((1389935687716664743298992602587098241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082P08AtanArgument : Rat := ((74467148599196297 : Rat) / 151065145625000000)
theorem q11EdgeS004G035082P08U_exact : q11EdgeS004G035082X - pinnedEdge 8 = q11EdgeS004G035082P08U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (40 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (521270040194374079 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 8) = N3.frac (521270040194374079) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P08U = N3.frac (521270040194374079) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (521270040194374079 : Int) * 1054187765894605000 = (521270040194374079 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 8) = q11EdgeS004G035082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P08LogArgument_exact : q11EdgeS004G035082P08U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P08LogArgument := by
  have hBridge1 : q11EdgeS004G035082P08U = N3.frac (521270040194374079) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521270040194374079 : Int) * (521270040194374079 : Int) * (1111311845761858516815968106025000000 : Int) = (271722454804244367908367602587098241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082P08U * q11EdgeS004G035082P08U) = N3.frac (271722454804244367908367602587098241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08U ^ 2) = (q11EdgeS004G035082P08U * q11EdgeS004G035082P08U) := pow_two q11EdgeS004G035082P08U
  have hBridge8 : (q11EdgeS004G035082P08U ^ 2) = N3.frac (271722454804244367908367602587098241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((271722454804244367908367602587098241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (1389935687716664743298992602587098241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P08U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P08LogArgument = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1389935687716664743298992602587098241 : Int) * 1111311845761858516815968106025000000 = (1389935687716664743298992602587098241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082P08U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P08AtanArgument_exact : q11EdgeS004G035082P08U / q11EdgeS004G035082Y = q11EdgeS004G035082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P08U = N3.frac (521270040194374079) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (521270040194374079 : Int) * 210837553178921 * (151065145625000000 : Int) = (74467148599196297 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P08U / q11EdgeS004G035082Y) = N3.frac (74467148599196297) (151065145625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P08AtanArgument = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hInt10 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74467148599196297 : Int) * 151065145625000000 = (74467148599196297 : Int) * 151065145625000000 := rfl
  have hBridge13 : (q11EdgeS004G035082P08U / q11EdgeS004G035082Y) = q11EdgeS004G035082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P08LogK : Int := 0
def q11EdgeS004G035082P08LogDown : Rat := ((1375176964353 : Rat) / 1099511627776)
def q11EdgeS004G035082P08LogUp : Rat := ((687588482177 : Rat) / 549755813888)
def q11EdgeS004G035082P08LogY : Rat := ((275665336577 : Rat) / 2474688592129)
theorem q11EdgeS004G035082P08LogK_exact : logRed q11EdgeS004G035082P08LogArgument = q11EdgeS004G035082P08LogK := by
  have hBridge1 : q11EdgeS004G035082P08LogArgument = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (25339206386878747573341266070135361 : Int) * 1389935687716664743298992602587098241 + (-31692154987690136103139379358479083 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P08LogArgument.num = (1389935687716664743298992602587098241 : Int) ∧ q11EdgeS004G035082P08LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (25339206386878747573341266070135361) (-31692154987690136103139379358479083) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1389935687716664743298992602587098241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1389935687716664743298992602587098241 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1389935687716664743298992602587098241 = 120 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1389935687716664743298992602587098241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (1389935687716664743298992602587098241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P08LogArgument / pow2z (1 : Int)) = N3.frac (1389935687716664743298992602587098241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1389935687716664743298992602587098241 : Int) * 3 ≤ (4 : Int) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4720687702944873904630767040438705277 rfl
  have hBridge42 : (q11EdgeS004G035082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2222623691523717033631936212050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222623691523717033631936212049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1389935687716664743298992602587098241 : Int) * 3 < (2 : Int) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275440319897439837366894616338705276 rfl
  have hBridge46 : (q11EdgeS004G035082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1389935687716664743298992602587098241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G035082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G035082P08LogDown_exact : rdn (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK) = q11EdgeS004G035082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogArgument = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1389935687716664743298992602587098241 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (1389935687716664743298992602587098241 : Int) * 1111311845761858516815968106025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK) = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111311845761858516815968106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1375176964353 : Int) * 1111311845761858516815968106025000000 ≤ (1389935687716664743298992602587098241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982116879882521531196706251511342016 rfl
  have hInt18 : (1389935687716664743298992602587098241 : Int) * 1099511627776 < ((1375176964353 : Int)+1) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129194965879336985619261854513657983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK)) = N3.frac (1375176964353) 1099511627776 := root129_rdn_cert (1375176964353 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P08LogDown = N3.frac (1375176964353) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375176964353 : Int) * 1099511627776 = (1375176964353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK)) = q11EdgeS004G035082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P08LogUp_exact : rup (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK) = q11EdgeS004G035082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogArgument = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1389935687716664743298992602587098241 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (1389935687716664743298992602587098241 : Int) * 1111311845761858516815968106025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK) = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111311845761858516815968106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1375176964354 : Int)-1) * 1111311845761858516815968106025000000 < (1389935687716664743298992602587098241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982116879882521531196706251511342015 rfl
  have hInt18 : (1389935687716664743298992602587098241 : Int) * 1099511627776 ≤ (1375176964354 : Int) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129194965879336985619261854513657984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK)) = N3.frac (1375176964354) 1099511627776 := root129_rup_cert (1375176964354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P08LogUp = N3.frac (687588482177) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375176964354 : Int) * 549755813888 = (687588482177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P08LogArgument / pow2z q11EdgeS004G035082P08LogK)) = q11EdgeS004G035082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P08LogY_exact : logCoordinate q11EdgeS004G035082P08LogDown = q11EdgeS004G035082P08LogY := by
  have hBridge1 : q11EdgeS004G035082P08LogDown = N3.frac (1375176964353) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1375176964353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (275665336577 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P08LogDown - (1 : Rat)) = N3.frac (275665336577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1375176964353 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2474688592129 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P08LogDown + (1 : Rat)) = N3.frac (2474688592129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275665336577 : Int) * 1099511627776 * (2474688592129 : Int) = (275665336577 : Int) * 1099511627776 * (2474688592129 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P08LogDown - (1 : Rat)) / (q11EdgeS004G035082P08LogDown + (1 : Rat))) = N3.frac (275665336577) (2474688592129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P08LogDown = ((q11EdgeS004G035082P08LogDown - (1 : Rat)) / (q11EdgeS004G035082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P08LogDown = N3.frac (275665336577) (2474688592129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt23 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275665336577 : Int) * 2474688592129 = (275665336577 : Int) * 2474688592129 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P08LogDown = q11EdgeS004G035082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P08LogH0 : Rat := ((29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908 : Rat) / 29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465)
def q11EdgeS004G035082P08LogH1 : Rat := ((1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867 : Rat) / 4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865)
def q11EdgeS004G035082P08LogH2 : Rat := ((160592807142248341905655352320239220626162850985948420983876336700194209548128 : Rat) / 795841490197149883568993750482250779467714992326281313471612693094430485648265)
def q11EdgeS004G035082P08LogH3 : Rat := ((3749133504995475507073331933415337485425116865289455 : Rat) / 25990549396051027983589683451497382340405325773092533)
def q11EdgeS004G035082P08LogH4 : Rat := ((68048842308258529574971412 : Rat) / 606284279173327799954511459)
def q11EdgeS004G035082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P08LogP1 : Rat := ((75991377790110694076929 : Rat) / 6124083628013412120752641)
def q11EdgeS004G035082P08LogP2 : Rat := ((5774689498439328874938066177192487163370071041 : Rat) / 37504400282901916282236195456706179423384308474881)
def q11EdgeS004G035082P08LogP3 : Rat := ((438826611296487879853055581218976898898909156175072511024708649113089 : Rat) / 229680083750981207379218975608153183107565654351019138087045510272562910721)
def q11EdgeS004G035082P08LogP4 : Rat := ((33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681 : Rat) / 1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161)
def q11EdgeS004G035082P08LogP5 : Rat := ((2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649 : Rat) / 8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201)
def q11EdgeS004G035082P08LogP6 : Rat := ((192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921 : Rat) / 52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841)
theorem q11EdgeS004G035082P08LogH6_exact : hsum (q11EdgeS004G035082P08LogY ^ 2) 6 0 = q11EdgeS004G035082P08LogH6 := by
  have hBridge1 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt2 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge6 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge8 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P08LogH5_exact : hsum (q11EdgeS004G035082P08LogY ^ 2) 5 1 = q11EdgeS004G035082P08LogH5 := by
  have hBridge1 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt2 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge6 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge8 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75991377790110694076929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6124083628013412120752641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH6)) = q11EdgeS004G035082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 5 0 q11EdgeS004G035082P08LogH6 q11EdgeS004G035082P08LogH5 q11EdgeS004G035082P08LogH6_exact hBridge32
theorem q11EdgeS004G035082P08LogH4_exact : hsum (q11EdgeS004G035082P08LogY ^ 2) 4 2 = q11EdgeS004G035082P08LogH4 := by
  have hBridge1 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt2 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge6 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge8 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogH4 = N3.frac (68048842308258529574971412) (606284279173327799954511459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67364919908147533328279051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75991377790110694076929 : Int) * (1 : Int) * (67364919908147533328279051 : Int) = (75991377790110694076929 : Int) * 6124083628013412120752641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH5) = N3.frac (75991377790110694076929) (67364919908147533328279051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67364919908147533328279051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (606284279173327799954511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67364919908147533328279051 + (75991377790110694076929 : Int) * 9) * (606284279173327799954511459 : Int) = (68048842308258529574971412 : Int) * 9 * 67364919908147533328279051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH5)) = N3.frac (68048842308258529574971412) (606284279173327799954511459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (606284279173327799954511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (606284279173327799954511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68048842308258529574971412 : Int) * 606284279173327799954511459 = (68048842308258529574971412 : Int) * 606284279173327799954511459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH5)) = q11EdgeS004G035082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 4 1 q11EdgeS004G035082P08LogH5 q11EdgeS004G035082P08LogH4 q11EdgeS004G035082P08LogH5_exact hBridge32
theorem q11EdgeS004G035082P08LogH3_exact : hsum (q11EdgeS004G035082P08LogY ^ 2) 3 3 = q11EdgeS004G035082P08LogH3 := by
  have hBridge1 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt2 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge6 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge8 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogH3 = N3.frac (3749133504995475507073331933415337485425116865289455) (25990549396051027983589683451497382340405325773092533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P08LogH4 = N3.frac (68048842308258529574971412) (606284279173327799954511459) := rfl
  have hInt19 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (606284279173327799954511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3712935628007289711941383350213911762915046539013219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75991377790110694076929 : Int) * (68048842308258529574971412 : Int) * (3712935628007289711941383350213911762915046539013219 : Int) = (5171125284026542161706940457346531787152903753748 : Int) * 6124083628013412120752641 * 606284279173327799954511459 := rfl
  have hBridge23 : ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH4) = N3.frac (5171125284026542161706940457346531787152903753748) (3712935628007289711941383350213911762915046539013219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3712935628007289711941383350213911762915046539013219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25990549396051027983589683451497382340405325773092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3712935628007289711941383350213911762915046539013219 + (5171125284026542161706940457346531787152903753748 : Int) * 7) * (25990549396051027983589683451497382340405325773092533 : Int) = (3749133504995475507073331933415337485425116865289455 : Int) * 7 * 3712935628007289711941383350213911762915046539013219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH4)) = N3.frac (3749133504995475507073331933415337485425116865289455) (25990549396051027983589683451497382340405325773092533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25990549396051027983589683451497382340405325773092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25990549396051027983589683451497382340405325773092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3749133504995475507073331933415337485425116865289455 : Int) * 25990549396051027983589683451497382340405325773092533 = (3749133504995475507073331933415337485425116865289455 : Int) * 25990549396051027983589683451497382340405325773092533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH4)) = q11EdgeS004G035082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 3 2 q11EdgeS004G035082P08LogH4 q11EdgeS004G035082P08LogH3 q11EdgeS004G035082P08LogH4_exact hBridge32
theorem q11EdgeS004G035082P08LogH2_exact : hsum (q11EdgeS004G035082P08LogY ^ 2) 2 4 = q11EdgeS004G035082P08LogH2 := by
  have hBridge1 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt2 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge6 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge8 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogH2 = N3.frac (160592807142248341905655352320239220626162850985948420983876336700194209548128) (795841490197149883568993750482250779467714992326281313471612693094430485648265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P08LogH3 = N3.frac (3749133504995475507073331933415337485425116865289455) (25990549396051027983589683451497382340405325773092533) := rfl
  have hInt19 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25990549396051027983589683451497382340405325773092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159168298039429976713798750096450155893542998465256262694322538618886097129653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75991377790110694076929 : Int) * (3749133504995475507073331933415337485425116865289455 : Int) * (159168298039429976713798750096450155893542998465256262694322538618886097129653 : Int) = (284901820563673038371320444757812946523970504138431657910759616261622483695 : Int) * 6124083628013412120752641 * 25990549396051027983589683451497382340405325773092533 := rfl
  have hBridge23 : ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH3) = N3.frac (284901820563673038371320444757812946523970504138431657910759616261622483695) (159168298039429976713798750096450155893542998465256262694322538618886097129653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159168298039429976713798750096450155893542998465256262694322538618886097129653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (795841490197149883568993750482250779467714992326281313471612693094430485648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159168298039429976713798750096450155893542998465256262694322538618886097129653 + (284901820563673038371320444757812946523970504138431657910759616261622483695 : Int) * 5) * (795841490197149883568993750482250779467714992326281313471612693094430485648265 : Int) = (160592807142248341905655352320239220626162850985948420983876336700194209548128 : Int) * 5 * 159168298039429976713798750096450155893542998465256262694322538618886097129653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH3)) = N3.frac (160592807142248341905655352320239220626162850985948420983876336700194209548128) (795841490197149883568993750482250779467714992326281313471612693094430485648265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (795841490197149883568993750482250779467714992326281313471612693094430485648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (795841490197149883568993750482250779467714992326281313471612693094430485648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160592807142248341905655352320239220626162850985948420983876336700194209548128 : Int) * 795841490197149883568993750482250779467714992326281313471612693094430485648265 = (160592807142248341905655352320239220626162850985948420983876336700194209548128 : Int) * 795841490197149883568993750482250779467714992326281313471612693094430485648265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH3)) = q11EdgeS004G035082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 2 3 q11EdgeS004G035082P08LogH3 q11EdgeS004G035082P08LogH2 q11EdgeS004G035082P08LogH3_exact hBridge32
theorem q11EdgeS004G035082P08LogH1_exact : hsum (q11EdgeS004G035082P08LogY ^ 2) 1 5 = q11EdgeS004G035082P08LogH1 := by
  have hBridge1 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt2 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge6 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge8 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogH1 = N3.frac (1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867) (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P08LogH2 = N3.frac (160592807142248341905655352320239220626162850985948420983876336700194209548128) (795841490197149883568993750482250779467714992326281313471612693094430485648265) := rfl
  have hInt19 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (795841490197149883568993750482250779467714992326281313471612693094430485648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75991377790110694076929 : Int) * (160592807142248341905655352320239220626162850985948420983876336700194209548128 : Int) * (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) = (12203668677920980692301792514307778985807798726268355914616830738836115429225534039118080827159938912 : Int) * 6124083628013412120752641 * 795841490197149883568993750482250779467714992326281313471612693094430485648265 := rfl
  have hBridge23 : ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH2) = N3.frac (12203668677920980692301792514307778985807798726268355914616830738836115429225534039118080827159938912) (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 + (12203668677920980692301792514307778985807798726268355914616830738836115429225534039118080827159938912 : Int) * 3) * (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) = (1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867 : Int) * 3 * 4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH2)) = N3.frac (1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867) (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867 : Int) * 4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 = (1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867 : Int) * 4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH2)) = q11EdgeS004G035082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 1 4 q11EdgeS004G035082P08LogH2 q11EdgeS004G035082P08LogH1 q11EdgeS004G035082P08LogH2_exact hBridge32
theorem q11EdgeS004G035082P08LogH0_exact : hsum (q11EdgeS004G035082P08LogY ^ 2) 0 6 = q11EdgeS004G035082P08LogH0 := by
  have hBridge1 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt2 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge6 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge8 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P08LogH0 = N3.frac (29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908) (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P08LogH1 = N3.frac (1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867) (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865) := rfl
  have hInt19 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75991377790110694076929 : Int) * (1636803615547974986156790715408492966021954788645118777403309757474194107172066325723744101867358544867 : Int) * (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) = (124382961917325269507847836312178970657039180444271612899555069690240984971057305468241816398786242153586877703249533196073443 : Int) * 6124083628013412120752641 * 4873799840610162016393466768682555561108440969756551264466078780206073975228522375053878063120595817865 := rfl
  have hBridge23 : ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH1) = N3.frac (124382961917325269507847836312178970657039180444271612899555069690240984971057305468241816398786242153586877703249533196073443) (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 + (124382961917325269507847836312178970657039180444271612899555069690240984971057305468241816398786242153586877703249533196073443 : Int) * 1) * (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) = (29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908 : Int) * 1 * 29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH1)) = N3.frac (29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908) (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908 : Int) * 29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 = (29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908 : Int) * 29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P08LogY ^ 2) * q11EdgeS004G035082P08LogH1)) = q11EdgeS004G035082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 0 5 q11EdgeS004G035082P08LogH1 q11EdgeS004G035082P08LogH0 q11EdgeS004G035082P08LogH1_exact hBridge32
theorem q11EdgeS004G035082P08LogP0_exact : (q11EdgeS004G035082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P08LogP0 := by
  have hBridge1 : q11EdgeS004G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P08LogP1_exact : (q11EdgeS004G035082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P08LogP1 := by
  have hBridge1 : q11EdgeS004G035082P08LogP1 = N3.frac (75991377790110694076929) (6124083628013412120752641) := rfl
  have hBridge2 : q11EdgeS004G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt4 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge8 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge10 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75991377790110694076929 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 1 * 6124083628013412120752641 := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogP0 * (q11EdgeS004G035082P08LogY ^ 2)) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75991377790110694076929 : Int) * 6124083628013412120752641 = (75991377790110694076929 : Int) * 6124083628013412120752641 := rfl
  have hBridge19 : (q11EdgeS004G035082P08LogP0 * (q11EdgeS004G035082P08LogY ^ 2)) = q11EdgeS004G035082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 0 q11EdgeS004G035082P08LogP0 q11EdgeS004G035082P08LogP1 q11EdgeS004G035082P08LogP0_exact hBridge19
theorem q11EdgeS004G035082P08LogP2_exact : (q11EdgeS004G035082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P08LogP2 := by
  have hBridge1 : q11EdgeS004G035082P08LogP2 = N3.frac (5774689498439328874938066177192487163370071041) (37504400282901916282236195456706179423384308474881) := rfl
  have hBridge2 : q11EdgeS004G035082P08LogP1 = N3.frac (75991377790110694076929) (6124083628013412120752641) := rfl
  have hBridge3 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt4 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge8 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge10 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge9.trans hBridge8
  have hInt11 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37504400282901916282236195456706179423384308474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75991377790110694076929 : Int) * (75991377790110694076929 : Int) * (37504400282901916282236195456706179423384308474881 : Int) = (5774689498439328874938066177192487163370071041 : Int) * 6124083628013412120752641 * 6124083628013412120752641 := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogP1 * (q11EdgeS004G035082P08LogY ^ 2)) = N3.frac (5774689498439328874938066177192487163370071041) (37504400282901916282236195456706179423384308474881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37504400282901916282236195456706179423384308474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37504400282901916282236195456706179423384308474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5774689498439328874938066177192487163370071041 : Int) * 37504400282901916282236195456706179423384308474881 = (5774689498439328874938066177192487163370071041 : Int) * 37504400282901916282236195456706179423384308474881 := rfl
  have hBridge19 : (q11EdgeS004G035082P08LogP1 * (q11EdgeS004G035082P08LogY ^ 2)) = q11EdgeS004G035082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 1 q11EdgeS004G035082P08LogP1 q11EdgeS004G035082P08LogP2 q11EdgeS004G035082P08LogP1_exact hBridge19
theorem q11EdgeS004G035082P08LogP3_exact : (q11EdgeS004G035082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P08LogP3 := by
  have hBridge1 : q11EdgeS004G035082P08LogP3 = N3.frac (438826611296487879853055581218976898898909156175072511024708649113089) (229680083750981207379218975608153183107565654351019138087045510272562910721) := rfl
  have hBridge2 : q11EdgeS004G035082P08LogP2 = N3.frac (5774689498439328874938066177192487163370071041) (37504400282901916282236195456706179423384308474881) := rfl
  have hBridge3 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt4 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge8 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge10 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge9.trans hBridge8
  have hInt11 : (37504400282901916282236195456706179423384308474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229680083750981207379218975608153183107565654351019138087045510272562910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5774689498439328874938066177192487163370071041 : Int) * (75991377790110694076929 : Int) * (229680083750981207379218975608153183107565654351019138087045510272562910721 : Int) = (438826611296487879853055581218976898898909156175072511024708649113089 : Int) * 37504400282901916282236195456706179423384308474881 * 6124083628013412120752641 := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogP2 * (q11EdgeS004G035082P08LogY ^ 2)) = N3.frac (438826611296487879853055581218976898898909156175072511024708649113089) (229680083750981207379218975608153183107565654351019138087045510272562910721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229680083750981207379218975608153183107565654351019138087045510272562910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229680083750981207379218975608153183107565654351019138087045510272562910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (438826611296487879853055581218976898898909156175072511024708649113089 : Int) * 229680083750981207379218975608153183107565654351019138087045510272562910721 = (438826611296487879853055581218976898898909156175072511024708649113089 : Int) * 229680083750981207379218975608153183107565654351019138087045510272562910721 := rfl
  have hBridge19 : (q11EdgeS004G035082P08LogP2 * (q11EdgeS004G035082P08LogY ^ 2)) = q11EdgeS004G035082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 2 q11EdgeS004G035082P08LogP2 q11EdgeS004G035082P08LogP3 q11EdgeS004G035082P08LogP2_exact hBridge19
theorem q11EdgeS004G035082P08LogP4_exact : (q11EdgeS004G035082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P08LogP4 := by
  have hBridge1 : q11EdgeS004G035082P08LogP4 = N3.frac (33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681) (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161) := rfl
  have hBridge2 : q11EdgeS004G035082P08LogP3 = N3.frac (438826611296487879853055581218976898898909156175072511024708649113089) (229680083750981207379218975608153183107565654351019138087045510272562910721) := rfl
  have hBridge3 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt4 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge8 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge10 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge9.trans hBridge8
  have hInt11 : (229680083750981207379218975608153183107565654351019138087045510272562910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438826611296487879853055581218976898898909156175072511024708649113089 : Int) * (75991377790110694076929 : Int) * (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 : Int) = (33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681 : Int) * 229680083750981207379218975608153183107565654351019138087045510272562910721 * 6124083628013412120752641 := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogP3 * (q11EdgeS004G035082P08LogY ^ 2)) = N3.frac (33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681) (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681 : Int) * 1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 = (33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681 : Int) * 1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 := rfl
  have hBridge19 : (q11EdgeS004G035082P08LogP3 * (q11EdgeS004G035082P08LogY ^ 2)) = q11EdgeS004G035082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 3 q11EdgeS004G035082P08LogP3 q11EdgeS004G035082P08LogP4 q11EdgeS004G035082P08LogP3_exact hBridge19
theorem q11EdgeS004G035082P08LogP5_exact : (q11EdgeS004G035082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P08LogP5 := by
  have hBridge1 : q11EdgeS004G035082P08LogP5 = N3.frac (2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649) (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201) := rfl
  have hBridge2 : q11EdgeS004G035082P08LogP4 = N3.frac (33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681) (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161) := rfl
  have hBridge3 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt4 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge8 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge10 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge9.trans hBridge8
  have hInt11 : (1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33347038803385467684739022168079272485232806942231436271450400931360816932718045941386823681 : Int) * (75991377790110694076929 : Int) * (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 : Int) = (2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649 : Int) * 1406580040580133338064492573934359469295365359237099932024842360809833759084710642151191360207964161 * 6124083628013412120752641 := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogP4 * (q11EdgeS004G035082P08LogY ^ 2)) = N3.frac (2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649) (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649 : Int) * 8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 = (2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649 : Int) * 8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 := rfl
  have hBridge19 : (q11EdgeS004G035082P08LogP4 * (q11EdgeS004G035082P08LogY ^ 2)) = q11EdgeS004G035082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 4 q11EdgeS004G035082P08LogP4 q11EdgeS004G035082P08LogP5 q11EdgeS004G035082P08LogP4_exact hBridge19
theorem q11EdgeS004G035082P08LogP6_exact : (q11EdgeS004G035082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P08LogP6 := by
  have hBridge1 : q11EdgeS004G035082P08LogP6 = N3.frac (192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921) (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841) := rfl
  have hBridge2 : q11EdgeS004G035082P08LogP5 = N3.frac (2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649) (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201) := rfl
  have hBridge3 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hInt4 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge8 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge10 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge9.trans hBridge8
  have hInt11 : (8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2534087423889545925505495950195232018932840031805894492666234380287561789944309988200708892065491874275491572955649 : Int) * (75991377790110694076929 : Int) * (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 : Int) = (192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921 : Int) * 8614013798007235419050263606427384050413429949446118264885114163198250904075746875554647029313728532676243364821313674099201 * 6124083628013412120752641 := rfl
  have hBridge15 : (q11EdgeS004G035082P08LogP5 * (q11EdgeS004G035082P08LogY ^ 2)) = N3.frac (192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921) (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921 : Int) * 52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 = (192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921 : Int) * 52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 := rfl
  have hBridge19 : (q11EdgeS004G035082P08LogP5 * (q11EdgeS004G035082P08LogY ^ 2)) = q11EdgeS004G035082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08LogY ^ 2) 5 q11EdgeS004G035082P08LogP5 q11EdgeS004G035082P08LogP6 q11EdgeS004G035082P08LogP5_exact hBridge19
def q11EdgeS004G035082P08LogPositive : QI := ⟨((122989346325 : Rat) / 549755813888), ((122989346327 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082P08LogPositive_exact : logPos q11EdgeS004G035082P08LogArgument q11EdgeS004G035082P08LogK = q11EdgeS004G035082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P08LogArgument q11EdgeS004G035082P08LogK q11EdgeS004G035082P08LogDown q11EdgeS004G035082P08LogUp q11EdgeS004G035082P08LogY q11EdgeS004G035082P08LogH0 q11EdgeS004G035082P08LogP6 q11EdgeS004G035082P08LogPositive
    q11EdgeS004G035082P08LogDown_exact q11EdgeS004G035082P08LogUp_exact q11EdgeS004G035082P08LogY_exact q11EdgeS004G035082P08LogH0_exact q11EdgeS004G035082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P08LogDown = N3.frac (1375176964353) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P08LogUp = N3.frac (687588482177) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082P08LogY = N3.frac (275665336577) (2474688592129) := rfl
  have hBridge7 : q11EdgeS004G035082P08LogH0 = N3.frac (29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908) (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465) := rfl
  have hBridge8 : q11EdgeS004G035082P08LogP6 = N3.frac (192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921) (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1375176964353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1375176964352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2474688592129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2474688592128 rfl
  have hInt15 : (0 : Int) * 2474688592129 ≤ (275665336577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275665336577 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G035082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (275665336577 : Int) * (29971940772012395996517011232583064705339573955275071400726475645172180367593520229265093772970855607876770136809101413949804908 : Int) * (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 : Int) = (8262225140782706363996069221136100161107602983458685702298970751041382326149619337524620280283477736357017772103143278073399572947306519916 : Int) * 2474688592129 * 29847557810095070727009163396270885734682534774830799787826920575481939382622462923796851956572069365723183259105851880753731465 := rfl
  have hBridge21 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0) = N3.frac (8262225140782706363996069221136100161107602983458685702298970751041382326149619337524620280283477736357017772103143278073399572947306519916) (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8262225140782706363996069221136100161107602983458685702298970751041382326149619337524620280283477736357017772103143278073399572947306519916 : Int) * (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 : Int) = (16524450281565412727992138442272200322215205966917371404597941502082764652299238675049240560566955472714035544206286556146799145894613039832 : Int) * 1 * 73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) = N3.frac (16524450281565412727992138442272200322215205966917371404597941502082764652299238675049240560566955472714035544206286556146799145894613039832) (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (130547100976842016477072138274466733160773219430348402197215616920269175624369580102845744399229498572390340710508511950492014579090624515961902674913946953311489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (275665336577 : Int) * (192568794781958864124888180301677684479353088460270100120045373660885490392438979380148448151220838792634694573671345733951753826311121921 : Int) * (130547100976842016477072138274466733160773219430348402197215616920269175624369580102845744399229498572390340710508511950492014579090624515961902674913946953311489 : Int) = (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417 : Int) * 2474688592129 * 52752940871857741648571227422460694328555659281903184265315474550037235314258391646275634456418079179278169354563229870723612211878365720703816739841 := rfl
  have hBridge31 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) = N3.frac (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417) (130547100976842016477072138274466733160773219430348402197215616920269175624369580102845744399229498572390340710508511950492014579090624515961902674913946953311489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2474688592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (275665336577 : Int) * (275665336577 : Int) * (6124083628013412120752641 : Int) = (75991377790110694076929 : Int) * 2474688592129 * 2474688592129 := rfl
  have hBridge36 : (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) = N3.frac (75991377790110694076929) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G035082P08LogY ^ 2) = (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogY) := pow_two q11EdgeS004G035082P08LogY
  have hBridge38 : (q11EdgeS004G035082P08LogY ^ 2) = N3.frac (75991377790110694076929) (6124083628013412120752641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6124083628013412120752641 - (75991377790110694076929 : Int) * 1) * (6124083628013412120752641 : Int) = (6048092250223301426675712 : Int) * 1 * 6124083628013412120752641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2)) = N3.frac (6048092250223301426675712) (6124083628013412120752641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (130547100976842016477072138274466733160773219430348402197215616920269175624369580102845744399229498572390340710508511950492014579090624515961902674913946953311489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6124083628013412120752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (128927192648948554846506849995307571983831611936087709572218074693987751947919815662183715774377098356319211747627069671552423001287931961371454047391161618792448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6048092250223301426675712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417 : Int) * 6124083628013412120752641 * (128927192648948554846506849995307571983831611936087709572218074693987751947919815662183715774377098356319211747627069671552423001287931961371454047391161618792448 : Int) = (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417 : Int) * 130547100976842016477072138274466733160773219430348402197215616920269175624369580102845744399229498572390340710508511950492014579090624515961902674913946953311489 * (6048092250223301426675712 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))) = N3.frac (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417) (128927192648948554846506849995307571983831611936087709572218074693987751947919815662183715774377098356319211747627069671552423001287931961371454047391161618792448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (128927192648948554846506849995307571983831611936087709572218074693987751947919815662183715774377098356319211747627069671552423001287931961371454047391161618792448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417 : Int) * (64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 : Int) = (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417 : Int) * 1 * 128927192648948554846506849995307571983831611936087709572218074693987751947919815662183715774377098356319211747627069671552423001287931961371454047391161618792448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2)))) = N3.frac (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417) (64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G035082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G035082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G035082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G035082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((687588482177 : Int) * 1099511627776 - (1375176964353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G035082P08LogUp - q11EdgeS004G035082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1375176964353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1375176964353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1375176964353 : Int) = (1 : Int) * 1099511627776 * (1375176964353 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G035082P08LogUp - q11EdgeS004G035082P08LogDown) / q11EdgeS004G035082P08LogDown) = N3.frac (1) (1375176964353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16524450281565412727992138442272200322215205966917371404597941502082764652299238675049240560566955472714035544206286556146799145894613039832 : Int) * 64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 - (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417 : Int) * 73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985) * (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) = (16656899947794691339607568715116307248950105365778591032074620588628603977707928558679225637707543452832662043285948601417418191428924463304357621339385249753058429 : Int) * 73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 * 64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) = N3.frac (16656899947794691339607568715116307248950105365778591032074620588628603977707928558679225637707543452832662043285948601417418191428924463304357621339385249753058429) (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G035082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16656899947794691339607568715116307248950105365778591032074620588628603977707928558679225637707543452832662043285948601417418191428924463304357621339385249753058429 : Int) * 1 + (0 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) * (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) = (16656899947794691339607568715116307248950105365778591032074620588628603977707928558679225637707543452832662043285948601417418191428924463304357621339385249753058429 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) + ((q11EdgeS004G035082P08LogK : Rat) * L2.lo)) = N3.frac (16656899947794691339607568715116307248950105365778591032074620588628603977707928558679225637707543452832662043285948601417418191428924463304357621339385249753058429) (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16524450281565412727992138442272200322215205966917371404597941502082764652299238675049240560566955472714035544206286556146799145894613039832 : Int) * 64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 + (53084541627795931606355910785351040289770878137624811841921796034739729368887391066762984791830525919227901388258707044330343314809503022670947804417 : Int) * 73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985) * (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) = (16656899947917316630767777317126989402864266268847961760572533903983443326548177333521355511071765947701790558159365053624295804701327556361567573321755139181261699 : Int) * 73863410815553108921064987059999718347473351808691115951124473991264903046448502220821332579611573387585634389412922410167658510484178638985 * 64463596324474277423253424997653785991915805968043854786109037346993875973959907831091857887188549178159605873813534835776211500643965980685727023695580809396224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) = N3.frac (16656899947917316630767777317126989402864266268847961760572533903983443326548177333521355511071765947701790558159365053624295804701327556361567573321755139181261699) (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1375176964353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((16656899947917316630767777317126989402864266268847961760572533903983443326548177333521355511071765947701790558159365053624295804701327556361567573321755139181261699 : Int) * 1375176964353 + (1 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) * (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) = (16656899947971459083473708118785374463542813380113516399121838359079050545785328966290568453746814223957973346269493562569693808821469310589522879199918316249559939 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 * 1375176964353 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) + ((q11EdgeS004G035082P08LogUp - q11EdgeS004G035082P08LogDown) / q11EdgeS004G035082P08LogDown)) = N3.frac (16656899947971459083473708118785374463542813380113516399121838359079050545785328966290568453746814223957973346269493562569693808821469310589522879199918316249559939) (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G035082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16656899947971459083473708118785374463542813380113516399121838359079050545785328966290568453746814223957973346269493562569693808821469310589522879199918316249559939 : Int) * 1 + (0 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) * (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Int) = (16656899947971459083473708118785374463542813380113516399121838359079050545785328966290568453746814223957973346269493562569693808821469310589522879199918316249559939 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) + ((q11EdgeS004G035082P08LogUp - q11EdgeS004G035082P08LogDown) / q11EdgeS004G035082P08LogDown)) + ((q11EdgeS004G035082P08LogK : Rat) * L2.hi)) = N3.frac (16656899947971459083473708118785374463542813380113516399121838359079050545785328966290568453746814223957973346269493562569693808821469310589522879199918316249559939) (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (245978692650 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 ≤ (16656899947794691339607568715116307248950105365778591032074620588628603977707928558679225637707543452832662043285948601417418191428924463304357621339385249753058429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41395703473700038913151527520723716605408696020815832757707022370419321618037493502496506775800508661322653632454075899797228335347850159955116660392197555857915904 rfl
  have hInt114 : (16656899947794691339607568715116307248950105365778591032074620588628603977707928558679225637707543452832662043285948601417418191428924463304357621339385249753058429 : Int) * 1099511627776 < ((245978692650 : Int)+1) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33059750281067751510706178351566406215254059872274819520248915765358605131886200042414589083902265639451691151800556835524295947895930547736898051976198278994722815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) + ((q11EdgeS004G035082P08LogK : Rat) * L2.lo))) = N3.frac (245978692650) 1099511627776 := root129_rdn_cert (245978692650 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((245978692654 : Int)-1) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 < (16656899947971459083473708118785374463542813380113516399121838359079050545785328966290568453746814223957973346269493562569693808821469310589522879199918316249559939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12387532005946642818688449840236037844694960711104557363763226775980862299539852492265545896701955777168664859111426379705017291209895164276563653928234720641941503 rfl
  have hInt118 : (16656899947971459083473708118785374463542813380113516399121838359079050545785328966290568453746814223957973346269493562569693808821469310589522879199918316249559939 : Int) * 1099511627776 ≤ (245978692654 : Int) * 74455453754767790423857705872290122820662755893090652277955938135777926749923693544911095859702774300774344784254632735321524283243780707692014712368395834852638720 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62067921748821147605169256032054084975967795181986094914192711359797064450383841052645549963000818523605679925143206355616506992033885543415451058440161114210697216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) + ((q11EdgeS004G035082P08LogUp - q11EdgeS004G035082P08LogDown) / q11EdgeS004G035082P08LogDown)) + ((q11EdgeS004G035082P08LogK : Rat) * L2.hi))) = N3.frac (245978692654) 1099511627776 := root129_rup_cert (245978692654 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G035082P08LogPositive.lo = N3.frac (122989346325) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G035082P08LogPositive.hi = N3.frac (122989346327) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (245978692650 : Int) * 549755813888 = (122989346325 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) + ((q11EdgeS004G035082P08LogK : Rat) * L2.lo))) = q11EdgeS004G035082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (245978692654 : Int) * 549755813888 = (122989346327 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P08LogY * q11EdgeS004G035082P08LogP6) / ((1 : Rat) - (q11EdgeS004G035082P08LogY ^ 2))))) + ((q11EdgeS004G035082P08LogUp - q11EdgeS004G035082P08LogDown) / q11EdgeS004G035082P08LogDown)) + ((q11EdgeS004G035082P08LogK : Rat) * L2.hi))) = q11EdgeS004G035082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G035082P08LogValue : QI := ⟨((122989346325 : Rat) / 549755813888), ((122989346327 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082P08LogValue_exact : logI q11EdgeS004G035082P08LogArgument = q11EdgeS004G035082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P08LogArgument q11EdgeS004G035082P08LogK q11EdgeS004G035082P08LogPositive q11EdgeS004G035082P08LogValue q11EdgeS004G035082P08LogK_exact q11EdgeS004G035082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P08LogArgument = N3.frac (1389935687716664743298992602587098241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (1389935687716664743298992602587098241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1389935687716664743298992602587098240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P08LogPositive.lo = N3.frac (122989346325) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G035082P08LogPositive.hi = N3.frac (122989346327) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G035082P08LogValue.lo = N3.frac (122989346325) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G035082P08LogValue.hi = N3.frac (122989346327) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (122989346325 : Int) * 549755813888 = (122989346325 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G035082P08LogPositive.lo = q11EdgeS004G035082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (122989346327 : Int) * 549755813888 = (122989346327 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G035082P08LogPositive.hi = q11EdgeS004G035082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P08AtanMagnitude : Rat := ((74467148599196297 : Rat) / 151065145625000000)
def q11EdgeS004G035082P08AtanReduced : Rat := ((74467148599196297 : Rat) / 151065145625000000)
def q11EdgeS004G035082P08AtanRatio : Rat := ((-2130848426607406 : Rat) / 376597439849196297)
def q11EdgeS004G035082P08AtanDown : Rat := ((-6221212293 : Rat) / 1099511627776)
def q11EdgeS004G035082P08AtanUp : Rat := ((-1555303073 : Rat) / 274877906944)
def q11EdgeS004G035082P08AtanIndex : Nat := 2
theorem q11EdgeS004G035082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P08AtanArgument = q11EdgeS004G035082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P08AtanArgument = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt5 : (0 : Int) * 151065145625000000 ≤ (74467148599196297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74467148599196297 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P08AtanMagnitude = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hInt8 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74467148599196297 : Int) * 151065145625000000 = (74467148599196297 : Int) * 151065145625000000 := rfl
  have hBridge11 : q11EdgeS004G035082P08AtanArgument = q11EdgeS004G035082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P08AtanMagnitude = q11EdgeS004G035082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P08AtanMagnitude = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (74467148599196297 : Int) * 1 ≤ (1 : Int) * 151065145625000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76597997025803703 rfl
  have hBridge6 : q11EdgeS004G035082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P08AtanReduced = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hInt8 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74467148599196297 : Int) * 151065145625000000 = (74467148599196297 : Int) * 151065145625000000 := rfl
  have hBridge11 : q11EdgeS004G035082P08AtanMagnitude = q11EdgeS004G035082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P08AtanIndex_exact : atIdx q11EdgeS004G035082P08AtanReduced = q11EdgeS004G035082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P08AtanReduced = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt12 : (1 : Int) * 151065145625000000 ≤ (74467148599196297 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 444672043168570376 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt24 : (3 : Int) * 151065145625000000 ≤ (74467148599196297 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142541751918570376 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (74467148599196297 : Int) * 8 < (5 : Int) * 151065145625000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159588539331429623 rfl
  have hBridge37 : q11EdgeS004G035082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G035082P08AtanIndex]
theorem q11EdgeS004G035082P08AtanRatio_exact : (q11EdgeS004G035082P08AtanReduced - (q11EdgeS004G035082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P08AtanReduced * ((q11EdgeS004G035082P08AtanIndex : Rat) / 4)) = q11EdgeS004G035082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P08AtanReduced = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G035082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G035082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74467148599196297 : Int) * 2 - (1 : Int) * 151065145625000000) * (151065145625000000 : Int) = (-1065424213303703 : Int) * 151065145625000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G035082P08AtanReduced - ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1065424213303703) (151065145625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302130291250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74467148599196297 : Int) * (1 : Int) * (302130291250000000 : Int) = (74467148599196297 : Int) * 151065145625000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G035082P08AtanReduced * ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (74467148599196297) (302130291250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (302130291250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302130291250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 302130291250000000 + (74467148599196297 : Int) * 1) * (302130291250000000 : Int) = (376597439849196297 : Int) * 1 * 302130291250000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P08AtanReduced * ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (376597439849196297) (302130291250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (302130291250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376597439849196297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (376597439849196297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1065424213303703 : Int) * 302130291250000000 * (376597439849196297 : Int) = (-2130848426607406 : Int) * 151065145625000000 * (376597439849196297 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P08AtanReduced - ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P08AtanReduced * ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2130848426607406) (376597439849196297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P08AtanRatio = N3.frac (-2130848426607406) (376597439849196297) := rfl
  have hInt35 : (376597439849196297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (376597439849196297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2130848426607406 : Int) * 376597439849196297 = (-2130848426607406 : Int) * 376597439849196297 := rfl
  have hBridge38 : ((q11EdgeS004G035082P08AtanReduced - ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P08AtanReduced * ((q11EdgeS004G035082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P08AtanDown_exact : rdn q11EdgeS004G035082P08AtanRatio = q11EdgeS004G035082P08AtanDown := by
  have hBridge1 : q11EdgeS004G035082P08AtanRatio = N3.frac (-2130848426607406) (376597439849196297) := rfl
  have hInt2 : 0 < (376597439849196297 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6221212293 : Int) * 376597439849196297 ≤ (-2130848426607406 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219110628709569965 rfl
  have hInt4 : (-2130848426607406 : Int) * 1099511627776 < ((-6221212293 : Int)+1) * 376597439849196297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157486811139626331 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P08AtanRatio) = N3.frac (-6221212293) 1099511627776 := root129_rdn_cert (-6221212293 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6221212293 : Int) * 1099511627776 = (-6221212293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P08AtanRatio) = q11EdgeS004G035082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P08AtanUp_exact : rup q11EdgeS004G035082P08AtanRatio = q11EdgeS004G035082P08AtanUp := by
  have hBridge1 : q11EdgeS004G035082P08AtanRatio = N3.frac (-2130848426607406) (376597439849196297) := rfl
  have hInt2 : 0 < (376597439849196297 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6221212292 : Int)-1) * 376597439849196297 < (-2130848426607406 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219110628709569964 rfl
  have hInt4 : (-2130848426607406 : Int) * 1099511627776 ≤ (-6221212292 : Int) * 376597439849196297 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157486811139626332 rfl
  have hBridge5 : (rup q11EdgeS004G035082P08AtanRatio) = N3.frac (-6221212292) 1099511627776 := root129_rup_cert (-6221212292 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P08AtanUp = N3.frac (-1555303073) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6221212292 : Int) * 274877906944 = (-1555303073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P08AtanRatio) = q11EdgeS004G035082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P08AtanH0 : Rat := ((994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G035082P08AtanH1 : Rat := ((822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G035082P08AtanH2 : Rat := ((136044112979241827777421228051158534009225960921923712719866057247462172357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G035082P08AtanH3 : Rat := ((16076117709768255981305853606147648813185910677271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G035082P08AtanH4 : Rat := ((13297835684419369752907295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P08AtanP1 : Rat := ((38703482394574317849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082P08AtanP2 : Rat := ((1497959549467124172750992742003679986801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082P08AtanP3 : Rat := ((57976251050585317408218829987271467216564821321697898711049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082P08AtanP4 : Rat := ((2243882811839749631500355346996510968874451193614981958300427138986855534213601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082P08AtanP5 : Rat := ((86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082P08AtanP6 : Rat := ((3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082P08AtanH6_exact : hsum (-q11EdgeS004G035082P08AtanDown ^ 2) 6 0 = q11EdgeS004G035082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge8 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (-38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P08AtanH5_exact : hsum (-q11EdgeS004G035082P08AtanDown ^ 2) 5 1 = q11EdgeS004G035082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge8 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (-38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38703482394574317849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH6)) = q11EdgeS004G035082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P08AtanDown ^ 2) 5 0 q11EdgeS004G035082P08AtanH6 q11EdgeS004G035082P08AtanH5 q11EdgeS004G035082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1defeacdce858418 : q11EdgeS004G035082P08AtanH4 = N3.frac (13297835684419369752907295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanH4_exact : hsum (-q11EdgeS004G035082P08AtanDown ^ 2) 4 2 = q11EdgeS004G035082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge8 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (-38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P08AtanH4 = N3.frac (13297835684419369752907295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1defeacdce858418
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38703482394574317849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-38703482394574317849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH5) = N3.frac (-38703482394574317849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-38703482394574317849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297835684419369752907295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH5)) = N3.frac (13297835684419369752907295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297835684419369752907295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297835684419369752907295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH5)) = q11EdgeS004G035082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P08AtanDown ^ 2) 4 1 q11EdgeS004G035082P08AtanH5 q11EdgeS004G035082P08AtanH4 q11EdgeS004G035082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8dec05f4cb50cc24 : q11EdgeS004G035082P08AtanH3 = N3.frac (16076117709768255981305853606147648813185910677271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanH3_exact : hsum (-q11EdgeS004G035082P08AtanDown ^ 2) 3 3 = q11EdgeS004G035082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge8 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (-38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P08AtanH3 = N3.frac (16076117709768255981305853606147648813185910677271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8dec05f4cb50cc24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P08AtanH4 = N3.frac (13297835684419369752907295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1defeacdce858418
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38703482394574317849 : Int) * (13297835684419369752907295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-57185838810874133525650533066343289906756495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH4) = N3.frac (-57185838810874133525650533066343289906756495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-57185838810874133525650533066343289906756495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076117709768255981305853606147648813185910677271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH4)) = N3.frac (16076117709768255981305853606147648813185910677271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076117709768255981305853606147648813185910677271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076117709768255981305853606147648813185910677271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH4)) = q11EdgeS004G035082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P08AtanDown ^ 2) 3 2 q11EdgeS004G035082P08AtanH4 q11EdgeS004G035082P08AtanH3 q11EdgeS004G035082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df1cde04288a8644 : q11EdgeS004G035082P08AtanH2 = N3.frac (136044112979241827777421228051158534009225960921923712719866057247462172357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanH2_exact : hsum (-q11EdgeS004G035082P08AtanDown ^ 2) 2 4 = q11EdgeS004G035082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge8 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (-38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P08AtanH2 = N3.frac (136044112979241827777421228051158534009225960921923712719866057247462172357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1cde04288a8644
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P08AtanH3 = N3.frac (16076117709768255981305853606147648813185910677271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8dec05f4cb50cc24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-38703482394574317849 : Int) * (16076117709768255981305853606147648813185910677271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-622201738753120098535901209238341898059827499789411099524050413910079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH3) = N3.frac (-622201738753120098535901209238341898059827499789411099524050413910079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-622201738753120098535901209238341898059827499789411099524050413910079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136044112979241827777421228051158534009225960921923712719866057247462172357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH3)) = N3.frac (136044112979241827777421228051158534009225960921923712719866057247462172357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136044112979241827777421228051158534009225960921923712719866057247462172357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136044112979241827777421228051158534009225960921923712719866057247462172357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH3)) = q11EdgeS004G035082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P08AtanDown ^ 2) 2 3 q11EdgeS004G035082P08AtanH3 q11EdgeS004G035082P08AtanH2 q11EdgeS004G035082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0eaacdc9b3f6f1d3 : q11EdgeS004G035082P08AtanH1 = N3.frac (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanH1_exact : hsum (-q11EdgeS004G035082P08AtanDown ^ 2) 1 5 = q11EdgeS004G035082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge8 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (-38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P08AtanH1 = N3.frac (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0eaacdc9b3f6f1d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P08AtanH2 = N3.frac (136044112979241827777421228051158534009225960921923712719866057247462172357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1cde04288a8644
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-38703482394574317849 : Int) * (136044112979241827777421228051158534009225960921923712719866057247462172357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-5265380931577565531187153798779830262790207043319578423896087084346715702566616318194939500093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH2) = N3.frac (-5265380931577565531187153798779830262790207043319578423896087084346715702566616318194939500093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-5265380931577565531187153798779830262790207043319578423896087084346715702566616318194939500093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH2)) = N3.frac (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH2)) = q11EdgeS004G035082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P08AtanDown ^ 2) 1 4 q11EdgeS004G035082P08AtanH2 q11EdgeS004G035082P08AtanH1 q11EdgeS004G035082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b528b11117d104a0 : q11EdgeS004G035082P08AtanH0 = N3.frac (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanH0_exact : hsum (-q11EdgeS004G035082P08AtanDown ^ 2) 0 6 = q11EdgeS004G035082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge8 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (-38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P08AtanH0 = N3.frac (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b528b11117d104a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P08AtanH1 = N3.frac (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0eaacdc9b3f6f1d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-38703482394574317849 : Int) * (822339212686755649025489795413881224631252870486181357694339330750301554278438911909885818652081481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-10609130413529984262272232856388244055398801648231863121522192660910317193373002848554444159905699505513604343180218123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH1) = N3.frac (-10609130413529984262272232856388244055398801648231863121522192660910317193373002848554444159905699505513604343180218123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-10609130413529984262272232856388244055398801648231863121522192660910317193373002848554444159905699505513604343180218123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH1)) = N3.frac (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P08AtanDown ^ 2)) * q11EdgeS004G035082P08AtanH1)) = q11EdgeS004G035082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P08AtanDown ^ 2) 0 5 q11EdgeS004G035082P08AtanH1 q11EdgeS004G035082P08AtanH0 q11EdgeS004G035082P08AtanH1_exact hBridge33
theorem q11EdgeS004G035082P08AtanP0_exact : (q11EdgeS004G035082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad373337962dbc1f : q11EdgeS004G035082P08AtanP1 = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanP1_exact : (q11EdgeS004G035082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P08AtanP1 = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad373337962dbc1f
  have hBridge2 : q11EdgeS004G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge10 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38703482394574317849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08AtanP0 * (q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38703482394574317849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (38703482394574317849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P08AtanP0 * (q11EdgeS004G035082P08AtanDown ^ 2)) = q11EdgeS004G035082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08AtanDown ^ 2) 0 q11EdgeS004G035082P08AtanP0 q11EdgeS004G035082P08AtanP1 q11EdgeS004G035082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3bcf85bdbba89b17 : q11EdgeS004G035082P08AtanP2 = N3.frac (1497959549467124172750992742003679986801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanP2_exact : (q11EdgeS004G035082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P08AtanP2 = N3.frac (1497959549467124172750992742003679986801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3bcf85bdbba89b17
  have hBridge2 : q11EdgeS004G035082P08AtanP1 = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad373337962dbc1f
  have hBridge3 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge10 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38703482394574317849 : Int) * (38703482394574317849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1497959549467124172750992742003679986801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08AtanP1 * (q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (1497959549467124172750992742003679986801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1497959549467124172750992742003679986801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1497959549467124172750992742003679986801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P08AtanP1 * (q11EdgeS004G035082P08AtanDown ^ 2)) = q11EdgeS004G035082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08AtanDown ^ 2) 1 q11EdgeS004G035082P08AtanP1 q11EdgeS004G035082P08AtanP2 q11EdgeS004G035082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1c0cf0d3298a76c : q11EdgeS004G035082P08AtanP3 = N3.frac (57976251050585317408218829987271467216564821321697898711049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanP3_exact : (q11EdgeS004G035082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P08AtanP3 = N3.frac (57976251050585317408218829987271467216564821321697898711049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1c0cf0d3298a76c
  have hBridge2 : q11EdgeS004G035082P08AtanP2 = N3.frac (1497959549467124172750992742003679986801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3bcf85bdbba89b17
  have hBridge3 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge10 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1497959549467124172750992742003679986801 : Int) * (38703482394574317849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (57976251050585317408218829987271467216564821321697898711049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08AtanP2 * (q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (57976251050585317408218829987271467216564821321697898711049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57976251050585317408218829987271467216564821321697898711049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (57976251050585317408218829987271467216564821321697898711049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P08AtanP2 * (q11EdgeS004G035082P08AtanDown ^ 2)) = q11EdgeS004G035082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08AtanDown ^ 2) 2 q11EdgeS004G035082P08AtanP2 q11EdgeS004G035082P08AtanP3 q11EdgeS004G035082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5e9c8c28c5719b6 : q11EdgeS004G035082P08AtanP4 = N3.frac (2243882811839749631500355346996510968874451193614981958300427138986855534213601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanP4_exact : (q11EdgeS004G035082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P08AtanP4 = N3.frac (2243882811839749631500355346996510968874451193614981958300427138986855534213601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5e9c8c28c5719b6
  have hBridge2 : q11EdgeS004G035082P08AtanP3 = N3.frac (57976251050585317408218829987271467216564821321697898711049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1c0cf0d3298a76c
  have hBridge3 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge10 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57976251050585317408218829987271467216564821321697898711049 : Int) * (38703482394574317849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2243882811839749631500355346996510968874451193614981958300427138986855534213601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08AtanP3 * (q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (2243882811839749631500355346996510968874451193614981958300427138986855534213601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2243882811839749631500355346996510968874451193614981958300427138986855534213601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2243882811839749631500355346996510968874451193614981958300427138986855534213601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P08AtanP3 * (q11EdgeS004G035082P08AtanDown ^ 2)) = q11EdgeS004G035082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08AtanDown ^ 2) 3 q11EdgeS004G035082P08AtanP3 q11EdgeS004G035082P08AtanP4 q11EdgeS004G035082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_27ad4dbc44190600 : q11EdgeS004G035082P08AtanP5 = N3.frac (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanP5_exact : (q11EdgeS004G035082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P08AtanP5 = N3.frac (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27ad4dbc44190600
  have hBridge2 : q11EdgeS004G035082P08AtanP4 = N3.frac (2243882811839749631500355346996510968874451193614981958300427138986855534213601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5e9c8c28c5719b6
  have hBridge3 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge10 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2243882811839749631500355346996510968874451193614981958300427138986855534213601 : Int) * (38703482394574317849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08AtanP4 * (q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P08AtanP4 * (q11EdgeS004G035082P08AtanDown ^ 2)) = q11EdgeS004G035082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08AtanDown ^ 2) 4 q11EdgeS004G035082P08AtanP4 q11EdgeS004G035082P08AtanP5 q11EdgeS004G035082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c415e6e035aee32b : q11EdgeS004G035082P08AtanP6 = N3.frac (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanP6_exact : (q11EdgeS004G035082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P08AtanP6 = N3.frac (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c415e6e035aee32b
  have hBridge2 : q11EdgeS004G035082P08AtanP5 = N3.frac (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27ad4dbc44190600
  have hBridge3 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6221212293 : Int) * (-6221212293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38703482394574317849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P08AtanDown ^ 2) = (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanDown) := pow_two q11EdgeS004G035082P08AtanDown
  have hBridge10 : (q11EdgeS004G035082P08AtanDown ^ 2) = N3.frac (38703482394574317849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86846078903527666562045867718285049788882888558638620198280662908922463176101725848524095232864249 : Int) * (38703482394574317849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P08AtanP5 * (q11EdgeS004G035082P08AtanDown ^ 2)) = N3.frac (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P08AtanP5 * (q11EdgeS004G035082P08AtanDown ^ 2)) = q11EdgeS004G035082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P08AtanDown ^ 2) 5 q11EdgeS004G035082P08AtanP5 q11EdgeS004G035082P08AtanP6 q11EdgeS004G035082P08AtanP5_exact hBridge19
def q11EdgeS004G035082P08AtanSeries : QI := ⟨((-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413 : Rat) / (5005 * 2 ^ 520)), ((-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G035082P08AtanShifted : QI := ⟨((750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Rat) / (477313995361328125 * 2 ^ 520)), ((150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G035082P08AtanPositive : QI := ⟨((750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Rat) / (477313995361328125 * 2 ^ 520)), ((150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G035082P08AtanValue : QI := ⟨((251782395691 : Rat) / 549755813888), ((62945598923 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_735e90cf857d1522 : q11EdgeS004G035082P08AtanSeries.lo = N3.frac (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b771b26475db39b2 : q11EdgeS004G035082P08AtanSeries.hi = N3.frac (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanSeries_exact : atser q11EdgeS004G035082P08AtanRatio = q11EdgeS004G035082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P08AtanRatio q11EdgeS004G035082P08AtanDown q11EdgeS004G035082P08AtanUp q11EdgeS004G035082P08AtanH0 q11EdgeS004G035082P08AtanP6 q11EdgeS004G035082P08AtanSeries
    q11EdgeS004G035082P08AtanDown_exact q11EdgeS004G035082P08AtanUp_exact q11EdgeS004G035082P08AtanH0_exact q11EdgeS004G035082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P08AtanDown = N3.frac (-6221212293) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P08AtanUp = N3.frac (-1555303073) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G035082P08AtanH0 = N3.frac (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b528b11117d104a0
  have hBridge7 : q11EdgeS004G035082P08AtanP6 = N3.frac (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c415e6e035aee32b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6221212293 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6221212292 rfl
  have hBridge11 : q11EdgeS004G035082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-6221212293 : Int) * (994155593933046277033266608988303183372881331437602820576682330075488424159290486929564906568693159403317207605164604731637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-6184853002130983717617241797784456057610402541969822029823129461021512202358976167444165021886550332224925556931683129244946070413641 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanH0) = N3.frac (-6184853002130983717617241797784456057610402541969822029823129461021512202358976167444165021886550332224925556931683129244946070413641) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082P08AtanDown) = N3.frac (6221212293) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6221212293) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6221212293 : Int) * (3361245685880495120506003037827001784164746302020742998122512468686733882867512899890447482124452849562341855594680401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20911022980792952772618462479224687506978652431357737080913450490239686398114993343134530229063543823596120821894056536107369493 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082P08AtanDown) * q11EdgeS004G035082P08AtanP6) = N3.frac (20911022980792952772618462479224687506978652431357737080913450490239686398114993343134530229063543823596120821894056536107369493) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20911022980792952772618462479224687506978652431357737080913450490239686398114993343134530229063543823596120821894056536107369493 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20911022980792952772618462479224687506978652431357737080913450490239686398114993343134530229063543823596120821894056536107369493 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082P08AtanDown) * q11EdgeS004G035082P08AtanP6) / (13 : Rat)) = N3.frac (20911022980792952772618462479224687506978652431357737080913450490239686398114993343134530229063543823596120821894056536107369493) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-6184853002130983717617241797784456057610402541969822029823129461021512202358976167444165021886550332224925556931683129244946070413641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20911022980792952772618462479224687506978652431357737080913450490239686398114993343134530229063543823596120821894056536107369493 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanH0) - (((-q11EdgeS004G035082P08AtanDown) * q11EdgeS004G035082P08AtanP6) / (13 : Rat))) = N3.frac (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-6184853002130983717617241797784456057610402541969822029823129461021512202358976167444165021886550332224925556931683129244946070413641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20911022980792952772618462479224687506978652431357737080913450490239686398114993343134530229063543823596120821894056536107369493 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-97201370302363591322173313693140126893638796976927012762972138768061769709962659810455154993211568450889699839260511745542448546370328735968808784577108253803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanH0) + (((-q11EdgeS004G035082P08AtanDown) * q11EdgeS004G035082P08AtanP6) / (13 : Rat))) = N3.frac (-97201370302363591322173313693140126893638796976927012762972138768061769709962659810455154993211568450889699839260511745542448546370328735968808784577108253803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1555303073 : Int) * 1099511627776 - (-6221212293 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G035082P08AtanUp - q11EdgeS004G035082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-97201370302363591322173313693140126893638796976927012762972138768061769709962659810455154993211568450889699839260511745542448546370328735968808784577108253803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanH0) + (((-q11EdgeS004G035082P08AtanDown) * q11EdgeS004G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P08AtanUp - q11EdgeS004G035082P08AtanDown)) = N3.frac (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082P08AtanSeries.lo = N3.frac (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_735e90cf857d1522
  have hBridge53 : q11EdgeS004G035082P08AtanSeries.hi = N3.frac (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b771b26475db39b2
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanH0) - (((-q11EdgeS004G035082P08AtanDown) * q11EdgeS004G035082P08AtanP6) / (13 : Rat))) = q11EdgeS004G035082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082P08AtanDown * q11EdgeS004G035082P08AtanH0) + (((-q11EdgeS004G035082P08AtanDown) * q11EdgeS004G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P08AtanUp - q11EdgeS004G035082P08AtanDown)) = q11EdgeS004G035082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a4ba839b503da794 : q11EdgeS004G035082P08AtanShifted.lo = N3.frac (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86f5580960b4adbd : q11EdgeS004G035082P08AtanShifted.hi = N3.frac (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanShifted_exact : atanS q11EdgeS004G035082P08AtanReduced = q11EdgeS004G035082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P08AtanReduced q11EdgeS004G035082P08AtanRatio q11EdgeS004G035082P08AtanIndex q11EdgeS004G035082P08AtanSeries q11EdgeS004G035082P08AtanShifted
    q11EdgeS004G035082P08AtanIndex_exact q11EdgeS004G035082P08AtanRatio_exact q11EdgeS004G035082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P08AtanSeries.lo = N3.frac (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_735e90cf857d1522
  have hBridge9 : q11EdgeS004G035082P08AtanSeries.hi = N3.frac (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b771b26475db39b2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-97201370302363591322173313709241614588849370611843228871975148148435332082108117362758511870696126977438244713474100021921377290539341768827232317379782763413 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G035082P08AtanSeries.lo) = N3.frac (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-97201370286739239827841772575075232758523999616655279058933958158011689127037674257662228064509436405056922523605577955279808398778611617693970916619125922923 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G035082P08AtanSeries.hi) = N3.frac (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P08AtanShifted.lo = N3.frac (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4ba839b503da794
  have hBridge21 : q11EdgeS004G035082P08AtanShifted.hi = N3.frac (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86f5580960b4adbd
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G035082P08AtanSeries.lo) = q11EdgeS004G035082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G035082P08AtanSeries.hi) = q11EdgeS004G035082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e115213f0232303f : q11EdgeS004G035082P08AtanPositive.lo = N3.frac (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1d437eb68b15077 : q11EdgeS004G035082P08AtanPositive.hi = N3.frac (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P08AtanPositive_exact : atanP q11EdgeS004G035082P08AtanMagnitude = q11EdgeS004G035082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P08AtanMagnitude q11EdgeS004G035082P08AtanReduced q11EdgeS004G035082P08AtanShifted q11EdgeS004G035082P08AtanPositive
    q11EdgeS004G035082P08AtanReduced_exact q11EdgeS004G035082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P08AtanMagnitude = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hInt5 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (74467148599196297 : Int) * 1 ≤ (1 : Int) * 151065145625000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76597997025803703 rfl
  have hBridge8 : q11EdgeS004G035082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P08AtanShifted.lo = N3.frac (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4ba839b503da794
  have hBridge10 : q11EdgeS004G035082P08AtanShifted.hi = N3.frac (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86f5580960b4adbd
  have hBridge11 : q11EdgeS004G035082P08AtanPositive.lo = N3.frac (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e115213f0232303f
  have hBridge12 : q11EdgeS004G035082P08AtanPositive.hi = N3.frac (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1d437eb68b15077
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G035082P08AtanShifted.lo = q11EdgeS004G035082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G035082P08AtanShifted.hi = q11EdgeS004G035082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G035082P08AtanValue_exact : atanI q11EdgeS004G035082P08AtanArgument = q11EdgeS004G035082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P08AtanArgument q11EdgeS004G035082P08AtanMagnitude q11EdgeS004G035082P08AtanPositive q11EdgeS004G035082P08AtanValue
    q11EdgeS004G035082P08AtanMagnitude_exact q11EdgeS004G035082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P08AtanArgument = N3.frac (74467148599196297) (151065145625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt7 : (0 : Int) * 151065145625000000 ≤ (74467148599196297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74467148599196297 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P08AtanPositive.lo = N3.frac (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e115213f0232303f
  have hBridge10 : q11EdgeS004G035082P08AtanPositive.hi = N3.frac (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1d437eb68b15077
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (503564791382 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1439986461369385822284014824425003175364816262327326871251433266153952279259163463427398505351039249702577792467322703923559400910827710206405778805467654347154686316518572032 rfl
  have hInt13 : (750338869165023349733611153236425346107830280084162694669440535316381966924970942291927412017827308257876706140910159746089752385833850811225369338291066794212440500220650107 : Int) * 1099511627776 < ((503564791382 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 198345537882633183657586618837210200319613081717227055884954063578162685841376151291678175858075780951440992938521111616553835990387929016785149253015033652845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P08AtanPositive.lo) = N3.frac (503564791382) 1099511627776 := root129_rdn_cert (503564791382 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((503564791384 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 287997292634150181461494802450331007964574804178029510764595907968194868073869540968957418556039967884182889143876439045159573662483146273647083811965639965114619584822902783 rfl
  have hInt17 : (150067773833302680801662849110393956562914085682682017394948782719195130124001758494543245038274616254442811543936422896378142068639737519849504241340806661409607059581607809 : Int) * 1099511627776 ≤ (503564791384 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39669107216253619726825486202111667172311064630881274662681557978228124946238381974857917685783038246620867937292324062863073717759981570991101799730897634885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS004G035082P08AtanPositive.hi) = N3.frac (503564791384) 1099511627776 := root129_rup_cert (503564791384 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P08AtanValue.lo = N3.frac (251782395691) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G035082P08AtanValue.hi = N3.frac (62945598923) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (503564791382 : Int) * 549755813888 = (251782395691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P08AtanPositive.lo) = q11EdgeS004G035082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (503564791384 : Int) * 137438953472 = (62945598923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P08AtanPositive.hi) = q11EdgeS004G035082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P08 : EV := ⟨⟨((2782451529 : Rat) / 137438953472), ((5564903059 : Rat) / 274877906944)⟩, ⟨((122989346325 : Rat) / 1099511627776), ((122989346327 : Rat) / 1099511627776)⟩, ⟨((251782395691 : Rat) / 549755813888), ((62945598923 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G035082P08AtU_exact : edge q11EdgeS004G035082P08U q11EdgeS004G035082Y = q11EdgeS004G035082P08 := by
  refine q11Edge082_exact q11EdgeS004G035082P08U q11EdgeS004G035082Y q11EdgeS004G035082P08LogArgument q11EdgeS004G035082P08AtanArgument q11EdgeS004G035082P08LogValue q11EdgeS004G035082P08AtanValue q11EdgeS004G035082P08
    q11EdgeS004G035082P08LogArgument_exact q11EdgeS004G035082P08AtanArgument_exact q11EdgeS004G035082P08LogValue_exact q11EdgeS004G035082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P08U = N3.frac (521270040194374079) (1054187765894605000) := rfl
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
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (521270040194374079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521270040194374079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P08LogValue.lo = N3.frac (122989346325) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G035082P08LogValue.hi = N3.frac (122989346327) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (122989346325 : Int) * (1099511627776 : Int) = (122989346325 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.lo) = N3.frac (122989346325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (122989346327 : Int) * (1099511627776 : Int) = (122989346327 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.hi) = N3.frac (122989346327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P08AtanValue.lo = N3.frac (251782395691) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G035082P08AtanValue.hi = N3.frac (62945598923) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((122989346325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-976522281451 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.lo) - (1 : Rat)) = N3.frac (-976522281451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (521270040194374079 : Int) * (-976522281451 : Int) * (1159091706460321960406548480000 : Int) = (-509031808902664647120016908629 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.lo) - (1 : Rat))) = N3.frac (-509031808902664647120016908629) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (251782395691 : Int) * (14488646330754024505081856 : Int) = (6656220247402650312828125 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.lo) = N3.frac (6656220247402650312828125) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-509031808902664647120016908629 : Int) * 14488646330754024505081856 + (6656220247402650312828125 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (23465810889547377906233091371 : Int) * 1159091706460321960406548480000 * 14488646330754024505081856 := rfl
  have hBridge57 : ((q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.lo)) = N3.frac (23465810889547377906233091371) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((122989346327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-976522281449 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.hi) - (1 : Rat)) = N3.frac (-976522281449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (521270040194374079 : Int) * (-976522281449 : Int) * (1159091706460321960406548480000 : Int) = (-509031808901622107039628160471 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.hi) - (1 : Rat))) = N3.frac (-509031808901622107039628160471) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (62945598923 : Int) * (3622161582688506126270464 : Int) = (1664055061857271678328125 : Int) * 210837553178921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.hi) = N3.frac (1664055061857271678328125) (3622161582688506126270464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-509031808901622107039628160471 : Int) * 3622161582688506126270464 + (1664055061857271678328125 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (23465810892704830025371839529 : Int) * 1159091706460321960406548480000 * 3622161582688506126270464 := rfl
  have hBridge77 : ((q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.hi)) = N3.frac (23465810892704830025371839529) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (22259612232 : Int) * 1159091706460321960406548480000 ≤ (23465810889547377906233091371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1116087893031138751495742160896 rfl
  have hInt80 : (23465810889547377906233091371 : Int) * 1099511627776 < ((22259612232 : Int)+1) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43003813429183208910806319103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.lo))) = N3.frac (22259612232) 1099511627776 := root129_rdn_cert (22259612232 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((22259612236 : Int)-1) * 1159091706460321960406548480000 < (23465810892704830025371839529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110468092789198540673598357503 rfl
  have hInt84 : (23465810892704830025371839529 : Int) * 1099511627776 ≤ (22259612236 : Int) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48623613671123419732950122496 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.hi))) = N3.frac (22259612236) 1099511627776 := root129_rup_cert (22259612236 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P08.g.lo = N3.frac (2782451529) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22259612232 : Int) * 137438953472 = (2782451529 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.lo))) = q11EdgeS004G035082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P08.g.hi = N3.frac (5564903059) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22259612236 : Int) * 274877906944 = (5564903059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P08AtanValue.hi))) = q11EdgeS004G035082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P08.l.lo = N3.frac (122989346325) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (122989346325 : Int) * 1099511627776 = (122989346325 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.lo) = q11EdgeS004G035082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P08.l.hi = N3.frac (122989346327) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (122989346327 : Int) * 1099511627776 = (122989346327 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P08LogValue.hi) = q11EdgeS004G035082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P08.a.lo = N3.frac (251782395691) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (251782395691 : Int) * 549755813888 = (251782395691 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G035082P08AtanValue.lo = q11EdgeS004G035082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P08.a.hi = N3.frac (62945598923) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (62945598923 : Int) * 137438953472 = (62945598923 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G035082P08AtanValue.hi = q11EdgeS004G035082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P08_exact : edge (q11EdgeS004G035082X - pinnedEdge 8) q11EdgeS004G035082Y = q11EdgeS004G035082P08 := by
  rw [q11EdgeS004G035082P08U_exact]
  exact q11EdgeS004G035082P08AtU_exact

end Li2Lean.P0.Q11Data
end
