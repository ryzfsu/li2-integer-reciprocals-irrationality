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
def q11EdgeS004G035082F04U : Rat := ((6582849694088352829 : Rat) / 1054187765894605000)
def q11EdgeS004G035082F04LogArgument : Rat := ((44452123327871540798091799874392303241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082F04AtanArgument : Rat := ((6582849694088352829 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082F04U_exact : q11EdgeS004G035082X + frequencyEdge 4 = q11EdgeS004G035082F04U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 2 + (9 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (6582849694088352829 : Int) * 1054187765894605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G035082X + frequencyEdge 4) = N3.frac (6582849694088352829) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082F04U = N3.frac (6582849694088352829) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6582849694088352829 : Int) * 1054187765894605000 = (6582849694088352829 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X + frequencyEdge 4) = q11EdgeS004G035082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082F04LogArgument_exact : q11EdgeS004G035082F04U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082F04LogArgument := by
  have hBridge1 : q11EdgeS004G035082F04U = N3.frac (6582849694088352829) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6582849694088352829 : Int) * (6582849694088352829 : Int) * (1111311845761858516815968106025000000 : Int) = (43333910094959120422701174874392303241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082F04U * q11EdgeS004G035082F04U) = N3.frac (43333910094959120422701174874392303241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04U ^ 2) = (q11EdgeS004G035082F04U * q11EdgeS004G035082F04U) := pow_two q11EdgeS004G035082F04U
  have hBridge8 : (q11EdgeS004G035082F04U ^ 2) = N3.frac (43333910094959120422701174874392303241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((43333910094959120422701174874392303241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (44452123327871540798091799874392303241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082F04U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (44452123327871540798091799874392303241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082F04LogArgument = N3.frac (44452123327871540798091799874392303241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44452123327871540798091799874392303241 : Int) * 1111311845761858516815968106025000000 = (44452123327871540798091799874392303241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082F04U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082F04AtanArgument_exact : q11EdgeS004G035082F04U / q11EdgeS004G035082Y = q11EdgeS004G035082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G035082F04U = N3.frac (6582849694088352829) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6582849694088352829 : Int) * 210837553178921 * (1057456019375000000 : Int) = (6582849694088352829 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082F04U / q11EdgeS004G035082Y) = N3.frac (6582849694088352829) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082F04AtanArgument = N3.frac (6582849694088352829) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6582849694088352829 : Int) * 1057456019375000000 = (6582849694088352829 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082F04U / q11EdgeS004G035082Y) = q11EdgeS004G035082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082F04LogK : Int := 5
def q11EdgeS004G035082F04LogDown : Rat := ((1374378697817 : Rat) / 1099511627776)
def q11EdgeS004G035082F04LogUp : Rat := ((687189348909 : Rat) / 549755813888)
def q11EdgeS004G035082F04LogY : Rat := ((274867070041 : Rat) / 2473890325593)
theorem q11EdgeS004G035082F04LogK_exact : logRed q11EdgeS004G035082F04LogArgument = q11EdgeS004G035082F04LogK := by
  have hBridge1 : q11EdgeS004G035082F04LogArgument = N3.frac (44452123327871540798091799874392303241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-392088384635398071411472026350669639 : Int) * 44452123327871540798091799874392303241 + (15683411722557593391102990836810213276 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082F04LogArgument.num = (44452123327871540798091799874392303241 : Int) ∧ q11EdgeS004G035082F04LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (-392088384635398071411472026350669639) (15683411722557593391102990836810213276) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 44452123327871540798091799874392303241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (44452123327871540798091799874392303241 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 44452123327871540798091799874392303241 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71123958128758945076221958785600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44452123327871540798091799874392303241 : Int) * 1 * (71123958128758945076221958785600000000 : Int) = (44452123327871540798091799874392303241 : Int) * 1111311845761858516815968106025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082F04LogArgument / pow2z (6 : Int)) = N3.frac (44452123327871540798091799874392303241) (71123958128758945076221958785600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (71123958128758945076221958785600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71123958128758945076221958785599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (44452123327871540798091799874392303241 : Int) * 3 ≤ (4 : Int) * 71123958128758945076221958785600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151139462531421157910612435519223090277 rfl
  have hBridge42 : (q11EdgeS004G035082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (71123958128758945076221958785600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71123958128758945076221958785599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (44452123327871540798091799874392303241 : Int) * 3 < (2 : Int) * 71123958128758945076221958785600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8891546273903267758168517948023090276 rfl
  have hBridge46 : (q11EdgeS004G035082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 119 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G035082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44452123327871540798091799874392303241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G035082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G035082F04LogDown_exact : rdn (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK) = q11EdgeS004G035082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogArgument = N3.frac (44452123327871540798091799874392303241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35561979064379472538110979392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44452123327871540798091799874392303241 : Int) * 1 * (35561979064379472538110979392800000000 : Int) = (44452123327871540798091799874392303241 : Int) * 1111311845761858516815968106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK) = N3.frac (44452123327871540798091799874392303241) (35561979064379472538110979392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35561979064379472538110979392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1374378697817 : Int) * 35561979064379472538110979392800000000 ≤ (44452123327871540798091799874392303241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30264496260829271663728329800110422016 rfl
  have hInt18 : (44452123327871540798091799874392303241 : Int) * 1099511627776 < ((1374378697817 : Int)+1) * 35561979064379472538110979392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5297482803550200874382649592689577983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK)) = N3.frac (1374378697817) 1099511627776 := root129_rdn_cert (1374378697817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F04LogDown = N3.frac (1374378697817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1374378697817 : Int) * 1099511627776 = (1374378697817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK)) = q11EdgeS004G035082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F04LogUp_exact : rup (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK) = q11EdgeS004G035082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogArgument = N3.frac (44452123327871540798091799874392303241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35561979064379472538110979392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44452123327871540798091799874392303241 : Int) * 1 * (35561979064379472538110979392800000000 : Int) = (44452123327871540798091799874392303241 : Int) * 1111311845761858516815968106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK) = N3.frac (44452123327871540798091799874392303241) (35561979064379472538110979392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35561979064379472538110979392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1374378697818 : Int)-1) * 35561979064379472538110979392800000000 < (44452123327871540798091799874392303241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30264496260829271663728329800110422015 rfl
  have hInt18 : (44452123327871540798091799874392303241 : Int) * 1099511627776 ≤ (1374378697818 : Int) * 35561979064379472538110979392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5297482803550200874382649592689577984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK)) = N3.frac (1374378697818) 1099511627776 := root129_rup_cert (1374378697818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F04LogUp = N3.frac (687189348909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1374378697818 : Int) * 549755813888 = (687189348909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082F04LogArgument / pow2z q11EdgeS004G035082F04LogK)) = q11EdgeS004G035082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F04LogY_exact : logCoordinate q11EdgeS004G035082F04LogDown = q11EdgeS004G035082F04LogY := by
  have hBridge1 : q11EdgeS004G035082F04LogDown = N3.frac (1374378697817) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1374378697817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (274867070041 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082F04LogDown - (1 : Rat)) = N3.frac (274867070041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1374378697817 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2473890325593 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082F04LogDown + (1 : Rat)) = N3.frac (2473890325593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274867070041 : Int) * 1099511627776 * (2473890325593 : Int) = (274867070041 : Int) * 1099511627776 * (2473890325593 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082F04LogDown - (1 : Rat)) / (q11EdgeS004G035082F04LogDown + (1 : Rat))) = N3.frac (274867070041) (2473890325593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082F04LogDown = ((q11EdgeS004G035082F04LogDown - (1 : Rat)) / (q11EdgeS004G035082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082F04LogDown = N3.frac (274867070041) (2473890325593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt23 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (274867070041 : Int) * 2473890325593 = (274867070041 : Int) * 2473890325593 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082F04LogDown = q11EdgeS004G035082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082F04LogH0 : Rat := ((1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596 : Rat) / 1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955)
def q11EdgeS004G035082F04LogH1 : Rat := ((60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161 : Rat) / 180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795)
def q11EdgeS004G035082F04LogH2 : Rat := ((5936105923314573106506508324528320318176717927650187047097480746168447338016 : Rat) / 29418608601390468419591389805347006042685892798592873207295523079849433180955)
def q11EdgeS004G035082F04LogH3 : Rat := ((138670764712977141066182552676078896520535688123165 : Rat) / 961371491512921731701622049088506056724215888726159)
def q11EdgeS004G035082F04LogH4 : Rat := ((2518571627015753742833084 : Rat) / 22440488924563011686272713)
def q11EdgeS004G035082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F04LogP1 : Rat := ((75551906192923999741681 : Rat) / 6120133343062639550801649)
def q11EdgeS004G035082F04LogP2 : Rat := ((5708090529384387824474684064300130554728705761 : Rat) / 37456032136867080455907352561889846365878541119201)
def q11EdgeS004G035082F04LogP3 : Rat := ((431257120216767162598701228994609689449153507491265871468199456524241 : Rat) / 229235911179665987685127712768937709423526437391632778238666413609216362449)
def q11EdgeS004G035082F04LogP4 : Rat := ((32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121 : Rat) / 1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401)
def q11EdgeS004G035082F04LogP5 : Rat := ((2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401 : Rat) / 8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249)
def q11EdgeS004G035082F04LogP6 : Rat := ((185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081 : Rat) / 52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601)
theorem q11EdgeS004G035082F04LogH6_exact : hsum (q11EdgeS004G035082F04LogY ^ 2) 6 0 = q11EdgeS004G035082F04LogH6 := by
  have hBridge1 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt2 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge6 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge8 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082F04LogH5_exact : hsum (q11EdgeS004G035082F04LogY ^ 2) 5 1 = q11EdgeS004G035082F04LogH5 := by
  have hBridge1 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt2 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge6 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge8 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75551906192923999741681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6120133343062639550801649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH6)) = q11EdgeS004G035082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 5 0 q11EdgeS004G035082F04LogH6 q11EdgeS004G035082F04LogH5 q11EdgeS004G035082F04LogH6_exact hBridge32
theorem q11EdgeS004G035082F04LogH4_exact : hsum (q11EdgeS004G035082F04LogY ^ 2) 4 2 = q11EdgeS004G035082F04LogH4 := by
  have hBridge1 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt2 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge6 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge8 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogH4 = N3.frac (2518571627015753742833084) (22440488924563011686272713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67321466773689035058818139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75551906192923999741681 : Int) * (1 : Int) * (67321466773689035058818139 : Int) = (75551906192923999741681 : Int) * 6120133343062639550801649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH5) = N3.frac (75551906192923999741681) (67321466773689035058818139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67321466773689035058818139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22440488924563011686272713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67321466773689035058818139 + (75551906192923999741681 : Int) * 9) * (22440488924563011686272713 : Int) = (2518571627015753742833084 : Int) * 9 * 67321466773689035058818139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH5)) = N3.frac (2518571627015753742833084) (22440488924563011686272713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22440488924563011686272713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22440488924563011686272713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2518571627015753742833084 : Int) * 22440488924563011686272713 = (2518571627015753742833084 : Int) * 22440488924563011686272713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH5)) = q11EdgeS004G035082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 4 1 q11EdgeS004G035082F04LogH5 q11EdgeS004G035082F04LogH4 q11EdgeS004G035082F04LogH5_exact hBridge32
theorem q11EdgeS004G035082F04LogH3_exact : hsum (q11EdgeS004G035082F04LogY ^ 2) 3 3 = q11EdgeS004G035082F04LogH3 := by
  have hBridge1 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt2 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge6 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge8 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogH3 = N3.frac (138670764712977141066182552676078896520535688123165) (961371491512921731701622049088506056724215888726159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F04LogH4 = N3.frac (2518571627015753742833084) (22440488924563011686272713) := rfl
  have hInt19 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22440488924563011686272713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137338784501845961671660292726929436674887984103737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75551906192923999741681 : Int) * (2518571627015753742833084 : Int) * (137338784501845961671660292726929436674887984103737 : Int) = (190282887304454199217465707021351406521100574204 : Int) * 6120133343062639550801649 * 22440488924563011686272713 := rfl
  have hBridge23 : ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH4) = N3.frac (190282887304454199217465707021351406521100574204) (137338784501845961671660292726929436674887984103737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137338784501845961671660292726929436674887984103737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (961371491512921731701622049088506056724215888726159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137338784501845961671660292726929436674887984103737 + (190282887304454199217465707021351406521100574204 : Int) * 7) * (961371491512921731701622049088506056724215888726159 : Int) = (138670764712977141066182552676078896520535688123165 : Int) * 7 * 137338784501845961671660292726929436674887984103737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH4)) = N3.frac (138670764712977141066182552676078896520535688123165) (961371491512921731701622049088506056724215888726159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (961371491512921731701622049088506056724215888726159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (961371491512921731701622049088506056724215888726159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138670764712977141066182552676078896520535688123165 : Int) * 961371491512921731701622049088506056724215888726159 = (138670764712977141066182552676078896520535688123165 : Int) * 961371491512921731701622049088506056724215888726159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH4)) = q11EdgeS004G035082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 3 2 q11EdgeS004G035082F04LogH4 q11EdgeS004G035082F04LogH3 q11EdgeS004G035082F04LogH4_exact hBridge32
theorem q11EdgeS004G035082F04LogH2_exact : hsum (q11EdgeS004G035082F04LogY ^ 2) 2 4 = q11EdgeS004G035082F04LogH2 := by
  have hBridge1 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt2 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge6 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge8 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogH2 = N3.frac (5936105923314573106506508324528320318176717927650187047097480746168447338016) (29418608601390468419591389805347006042685892798592873207295523079849433180955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F04LogH3 = N3.frac (138670764712977141066182552676078896520535688123165) (961371491512921731701622049088506056724215888726159) := rfl
  have hInt19 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (961371491512921731701622049088506056724215888726159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5883721720278093683918277961069401208537178559718574641459104615969886636191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75551906192923999741681 : Int) * (138670764712977141066182552676078896520535688123165 : Int) * (5883721720278093683918277961069401208537178559718574641459104615969886636191 : Int) = (10476840607295884517646072691783821927907873586322481127675226039712140365 : Int) * 6120133343062639550801649 * 961371491512921731701622049088506056724215888726159 := rfl
  have hBridge23 : ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH3) = N3.frac (10476840607295884517646072691783821927907873586322481127675226039712140365) (5883721720278093683918277961069401208537178559718574641459104615969886636191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5883721720278093683918277961069401208537178559718574641459104615969886636191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29418608601390468419591389805347006042685892798592873207295523079849433180955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5883721720278093683918277961069401208537178559718574641459104615969886636191 + (10476840607295884517646072691783821927907873586322481127675226039712140365 : Int) * 5) * (29418608601390468419591389805347006042685892798592873207295523079849433180955 : Int) = (5936105923314573106506508324528320318176717927650187047097480746168447338016 : Int) * 5 * 5883721720278093683918277961069401208537178559718574641459104615969886636191 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH3)) = N3.frac (5936105923314573106506508324528320318176717927650187047097480746168447338016) (29418608601390468419591389805347006042685892798592873207295523079849433180955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29418608601390468419591389805347006042685892798592873207295523079849433180955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29418608601390468419591389805347006042685892798592873207295523079849433180955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5936105923314573106506508324528320318176717927650187047097480746168447338016 : Int) * 29418608601390468419591389805347006042685892798592873207295523079849433180955 = (5936105923314573106506508324528320318176717927650187047097480746168447338016 : Int) * 29418608601390468419591389805347006042685892798592873207295523079849433180955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH3)) = q11EdgeS004G035082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 2 3 q11EdgeS004G035082F04LogH3 q11EdgeS004G035082F04LogH2 q11EdgeS004G035082F04LogH3_exact hBridge32
theorem q11EdgeS004G035082F04LogH1_exact : hsum (q11EdgeS004G035082F04LogY ^ 2) 1 5 = q11EdgeS004G035082F04LogH1 := by
  have hBridge1 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt2 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge6 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge8 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogH1 = N3.frac (60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161) (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F04LogH2 = N3.frac (5936105923314573106506508324528320318176717927650187047097480746168447338016) (29418608601390468419591389805347006042685892798592873207295523079849433180955) := rfl
  have hInt19 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29418608601390468419591389805347006042685892798592873207295523079849433180955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75551906192923999741681 : Int) * (5936105923314573106506508324528320318176717927650187047097480746168447338016 : Int) * (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) = (448484117869523133389039461317945552718424429438435685867619525692894101102362463865911636091044896 : Int) * 6120133343062639550801649 * 29418608601390468419591389805347006042685892798592873207295523079849433180955 := rfl
  have hBridge23 : ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH2) = N3.frac (448484117869523133389039461317945552718424429438435685867619525692894101102362463865911636091044896) (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 + (448484117869523133389039461317945552718424429438435685867619525692894101102362463865911636091044896 : Int) * 3) * (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) = (60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161 : Int) * 3 * 180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH2)) = N3.frac (60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161) (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161 : Int) * 180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 = (60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161 : Int) * 180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH2)) = q11EdgeS004G035082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 1 4 q11EdgeS004G035082F04LogH2 q11EdgeS004G035082F04LogH1 q11EdgeS004G035082F04LogH2_exact hBridge32
theorem q11EdgeS004G035082F04LogH0_exact : hsum (q11EdgeS004G035082F04LogY ^ 2) 0 6 = q11EdgeS004G035082F04LogH0 := by
  have hBridge1 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt2 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge6 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge8 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F04LogH0 = N3.frac (1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596) (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F04LogH1 = N3.frac (60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161) (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795) := rfl
  have hInt19 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75551906192923999741681 : Int) * (60463753253829246588432508016718937161532743059711627006369580573234158743403988939270347646200843161 : Int) * (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) = (4568151813905410495422890825074231595988215814150209024114125226863610463222979449679989523635504890112889398373808395493641 : Int) * 6120133343062639550801649 * 180045807407879170365130405666202974826442955890819573961505883142623793926904879426213308030329394795 := rfl
  have hBridge23 : ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH1) = N3.frac (4568151813905410495422890825074231595988215814150209024114125226863610463222979449679989523635504890112889398373808395493641) (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 + (4568151813905410495422890825074231595988215814150209024114125226863610463222979449679989523635504890112889398373808395493641 : Int) * 1) * (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) = (1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596 : Int) * 1 * 1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH1)) = N3.frac (1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596) (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596 : Int) * 1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 = (1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596 : Int) * 1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F04LogY ^ 2) * q11EdgeS004G035082F04LogH1)) = q11EdgeS004G035082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 0 5 q11EdgeS004G035082F04LogH1 q11EdgeS004G035082F04LogH0 q11EdgeS004G035082F04LogH1_exact hBridge32
theorem q11EdgeS004G035082F04LogP0_exact : (q11EdgeS004G035082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F04LogP0 := by
  have hBridge1 : q11EdgeS004G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082F04LogP1_exact : (q11EdgeS004G035082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F04LogP1 := by
  have hBridge1 : q11EdgeS004G035082F04LogP1 = N3.frac (75551906192923999741681) (6120133343062639550801649) := rfl
  have hBridge2 : q11EdgeS004G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt4 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge8 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge10 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75551906192923999741681 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 1 * 6120133343062639550801649 := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogP0 * (q11EdgeS004G035082F04LogY ^ 2)) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75551906192923999741681 : Int) * 6120133343062639550801649 = (75551906192923999741681 : Int) * 6120133343062639550801649 := rfl
  have hBridge19 : (q11EdgeS004G035082F04LogP0 * (q11EdgeS004G035082F04LogY ^ 2)) = q11EdgeS004G035082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 0 q11EdgeS004G035082F04LogP0 q11EdgeS004G035082F04LogP1 q11EdgeS004G035082F04LogP0_exact hBridge19
theorem q11EdgeS004G035082F04LogP2_exact : (q11EdgeS004G035082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F04LogP2 := by
  have hBridge1 : q11EdgeS004G035082F04LogP2 = N3.frac (5708090529384387824474684064300130554728705761) (37456032136867080455907352561889846365878541119201) := rfl
  have hBridge2 : q11EdgeS004G035082F04LogP1 = N3.frac (75551906192923999741681) (6120133343062639550801649) := rfl
  have hBridge3 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt4 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge8 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge10 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge9.trans hBridge8
  have hInt11 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37456032136867080455907352561889846365878541119201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75551906192923999741681 : Int) * (75551906192923999741681 : Int) * (37456032136867080455907352561889846365878541119201 : Int) = (5708090529384387824474684064300130554728705761 : Int) * 6120133343062639550801649 * 6120133343062639550801649 := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogP1 * (q11EdgeS004G035082F04LogY ^ 2)) = N3.frac (5708090529384387824474684064300130554728705761) (37456032136867080455907352561889846365878541119201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37456032136867080455907352561889846365878541119201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37456032136867080455907352561889846365878541119201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5708090529384387824474684064300130554728705761 : Int) * 37456032136867080455907352561889846365878541119201 = (5708090529384387824474684064300130554728705761 : Int) * 37456032136867080455907352561889846365878541119201 := rfl
  have hBridge19 : (q11EdgeS004G035082F04LogP1 * (q11EdgeS004G035082F04LogY ^ 2)) = q11EdgeS004G035082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 1 q11EdgeS004G035082F04LogP1 q11EdgeS004G035082F04LogP2 q11EdgeS004G035082F04LogP1_exact hBridge19
theorem q11EdgeS004G035082F04LogP3_exact : (q11EdgeS004G035082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F04LogP3 := by
  have hBridge1 : q11EdgeS004G035082F04LogP3 = N3.frac (431257120216767162598701228994609689449153507491265871468199456524241) (229235911179665987685127712768937709423526437391632778238666413609216362449) := rfl
  have hBridge2 : q11EdgeS004G035082F04LogP2 = N3.frac (5708090529384387824474684064300130554728705761) (37456032136867080455907352561889846365878541119201) := rfl
  have hBridge3 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt4 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge8 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge10 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge9.trans hBridge8
  have hInt11 : (37456032136867080455907352561889846365878541119201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229235911179665987685127712768937709423526437391632778238666413609216362449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5708090529384387824474684064300130554728705761 : Int) * (75551906192923999741681 : Int) * (229235911179665987685127712768937709423526437391632778238666413609216362449 : Int) = (431257120216767162598701228994609689449153507491265871468199456524241 : Int) * 37456032136867080455907352561889846365878541119201 * 6120133343062639550801649 := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogP2 * (q11EdgeS004G035082F04LogY ^ 2)) = N3.frac (431257120216767162598701228994609689449153507491265871468199456524241) (229235911179665987685127712768937709423526437391632778238666413609216362449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229235911179665987685127712768937709423526437391632778238666413609216362449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229235911179665987685127712768937709423526437391632778238666413609216362449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (431257120216767162598701228994609689449153507491265871468199456524241 : Int) * 229235911179665987685127712768937709423526437391632778238666413609216362449 = (431257120216767162598701228994609689449153507491265871468199456524241 : Int) * 229235911179665987685127712768937709423526437391632778238666413609216362449 := rfl
  have hBridge19 : (q11EdgeS004G035082F04LogP2 * (q11EdgeS004G035082F04LogY ^ 2)) = q11EdgeS004G035082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 2 q11EdgeS004G035082F04LogP2 q11EdgeS004G035082F04LogP3 q11EdgeS004G035082F04LogP2_exact hBridge19
theorem q11EdgeS004G035082F04LogP4_exact : (q11EdgeS004G035082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F04LogP4 := by
  have hBridge1 : q11EdgeS004G035082F04LogP4 = N3.frac (32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121) (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401) := rfl
  have hBridge2 : q11EdgeS004G035082F04LogP3 = N3.frac (431257120216767162598701228994609689449153507491265871468199456524241) (229235911179665987685127712768937709423526437391632778238666413609216362449) := rfl
  have hBridge3 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt4 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge8 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge10 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge9.trans hBridge8
  have hInt11 : (229235911179665987685127712768937709423526437391632778238666413609216362449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431257120216767162598701228994609689449153507491265871468199456524241 : Int) * (75551906192923999741681 : Int) * (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 : Int) = (32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121 : Int) * 229235911179665987685127712768937709423526437391632778238666413609216362449 * 6120133343062639550801649 := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogP3 * (q11EdgeS004G035082F04LogY ^ 2)) = N3.frac (32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121) (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121 : Int) * 1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 = (32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121 : Int) * 1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 := rfl
  have hBridge19 : (q11EdgeS004G035082F04LogP3 * (q11EdgeS004G035082F04LogY ^ 2)) = q11EdgeS004G035082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 3 q11EdgeS004G035082F04LogP3 q11EdgeS004G035082F04LogP4 q11EdgeS004G035082F04LogP3_exact hBridge19
theorem q11EdgeS004G035082F04LogP5_exact : (q11EdgeS004G035082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F04LogP5 := by
  have hBridge1 : q11EdgeS004G035082F04LogP5 = N3.frac (2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401) (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249) := rfl
  have hBridge2 : q11EdgeS004G035082F04LogP4 = N3.frac (32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121) (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401) := rfl
  have hBridge3 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt4 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge8 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge10 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge9.trans hBridge8
  have hInt11 : (1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32582297491647740841841471015001984991173814532180325852602579414065146052034855274114589121 : Int) * (75551906192923999741681 : Int) * (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 : Int) = (2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401 : Int) * 1402954343438019509338678485710672531115139916032360316583162725786678913716141917606856945690878401 * 6120133343062639550801649 := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogP4 * (q11EdgeS004G035082F04LogY ^ 2)) = N3.frac (2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401) (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401 : Int) * 8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 = (2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401 : Int) * 8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 := rfl
  have hBridge19 : (q11EdgeS004G035082F04LogP4 * (q11EdgeS004G035082F04LogY ^ 2)) = q11EdgeS004G035082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 4 q11EdgeS004G035082F04LogP4 q11EdgeS004G035082F04LogP5 q11EdgeS004G035082F04LogP4_exact hBridge19
theorem q11EdgeS004G035082F04LogP6_exact : (q11EdgeS004G035082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F04LogP6 := by
  have hBridge1 : q11EdgeS004G035082F04LogP6 = N3.frac (185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081) (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601) := rfl
  have hBridge2 : q11EdgeS004G035082F04LogP5 = N3.frac (2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401) (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249) := rfl
  have hBridge3 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hInt4 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge8 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge10 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge9.trans hBridge8
  have hInt11 : (8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2461654683638913054057189933453625747441170866509641187736528523898195429360267019674387626386105838025797452852401 : Int) * (75551906192923999741681 : Int) * (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 : Int) = (185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081 : Int) * 8586267656069576882856326021373576528213412999157756926933875664697871991217806966379517280710547121018694868799506529283249 * 6120133343062639550801649 := rfl
  have hBridge15 : (q11EdgeS004G035082F04LogP5 * (q11EdgeS004G035082F04LogY ^ 2)) = N3.frac (185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081) (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081 : Int) * 52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 = (185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081 : Int) * 52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 := rfl
  have hBridge19 : (q11EdgeS004G035082F04LogP5 * (q11EdgeS004G035082F04LogY ^ 2)) = q11EdgeS004G035082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04LogY ^ 2) 5 q11EdgeS004G035082F04LogP5 q11EdgeS004G035082F04LogP6 q11EdgeS004G035082F04LogP5_exact hBridge19
def q11EdgeS004G035082F04LogPositive : QI := ⟨((506994647963 : Rat) / 137438953472), ((1013989295927 : Rat) / 274877906944)⟩
theorem q11EdgeS004G035082F04LogPositive_exact : logPos q11EdgeS004G035082F04LogArgument q11EdgeS004G035082F04LogK = q11EdgeS004G035082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082F04LogArgument q11EdgeS004G035082F04LogK q11EdgeS004G035082F04LogDown q11EdgeS004G035082F04LogUp q11EdgeS004G035082F04LogY q11EdgeS004G035082F04LogH0 q11EdgeS004G035082F04LogP6 q11EdgeS004G035082F04LogPositive
    q11EdgeS004G035082F04LogDown_exact q11EdgeS004G035082F04LogUp_exact q11EdgeS004G035082F04LogY_exact q11EdgeS004G035082F04LogH0_exact q11EdgeS004G035082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F04LogDown = N3.frac (1374378697817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082F04LogUp = N3.frac (687189348909) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082F04LogY = N3.frac (274867070041) (2473890325593) := rfl
  have hBridge7 : q11EdgeS004G035082F04LogH0 = N3.frac (1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596) (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955) := rfl
  have hBridge8 : q11EdgeS004G035082F04LogP6 = N3.frac (185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081) (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1374378697817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1374378697816 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2473890325593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2473890325592 rfl
  have hInt15 : (0 : Int) * 2473890325593 ≤ (274867070041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274867070041 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G035082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (274867070041 : Int) * (1106472501009501110461984730234683219383376217372729014647294835529757182669508206801718040548155718754178730894310479653510596 : Int) * (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 : Int) = (304132854433418984935821634713289162829697839571643547072370904468735342868542543633992145250483195980179542486158929179321802402267654436 : Int) * 2473890325593 * 1101904349195595699966561839409608987787388001558578805623180710302893572206285227352038051024520213864065841495936671258016955 := rfl
  have hBridge21 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0) = N3.frac (304132854433418984935821634713289162829697839571643547072370904468735342868542543633992145250483195980179542486158929179321802402267654436) (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (304132854433418984935821634713289162829697839571643547072370904468735342868542543633992145250483195980179542486158929179321802402267654436 : Int) * (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 : Int) = (608265708866837969871643269426578325659395679143287094144741808937470685737085087267984290500966391960359084972317858358643604804535308872 : Int) * 1 * 2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) = N3.frac (608265708866837969871643269426578325659395679143287094144741808937470685737085087267984290500966391960359084972317858358643604804535308872) (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (130000717466888523682670420958814876883736017365629550903747271659479058380930900809519802728502553479046483352101863995199514775628947185442391094576616115942393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274867070041 : Int) * (185982703737659164552763218294443517340463129116008257906848755240853241618279677254381693943032930158221220167800506047416638300620626081 : Int) * (130000717466888523682670420958814876883736017365629550903747271659479058380930900809519802728502553479046483352101863995199514775628947185442391094576616115942393 : Int) = (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321 : Int) * 2473890325593 * 52549102974371713757709931906739999584678111230300975830114373802008071928710143670493835466169951995591276593361606268999043948366027149591337277601 := rfl
  have hBridge31 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) = N3.frac (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321) (130000717466888523682670420958814876883736017365629550903747271659479058380930900809519802728502553479046483352101863995199514775628947185442391094576616115942393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2473890325593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (274867070041 : Int) * (274867070041 : Int) * (6120133343062639550801649 : Int) = (75551906192923999741681 : Int) * 2473890325593 * 2473890325593 := rfl
  have hBridge36 : (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) = N3.frac (75551906192923999741681) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G035082F04LogY ^ 2) = (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogY) := pow_two q11EdgeS004G035082F04LogY
  have hBridge38 : (q11EdgeS004G035082F04LogY ^ 2) = N3.frac (75551906192923999741681) (6120133343062639550801649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6120133343062639550801649 - (75551906192923999741681 : Int) * 1) * (6120133343062639550801649 : Int) = (6044581436869715551059968 : Int) * 1 * 6120133343062639550801649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2)) = N3.frac (6044581436869715551059968) (6120133343062639550801649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (130000717466888523682670420958814876883736017365629550903747271659479058380930900809519802728502553479046483352101863995199514775628947185442391094576616115942393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6120133343062639550801649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (128395882823505386513075619304513404157349530465552714666409373627905782954989985061417576403239409368981113004148064830535100993522169129748650243920670517886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6044581436869715551059968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321 : Int) * 6120133343062639550801649 * (128395882823505386513075619304513404157349530465552714666409373627905782954989985061417576403239409368981113004148064830535100993522169129748650243920670517886976 : Int) = (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321 : Int) * 130000717466888523682670420958814876883736017365629550903747271659479058380930900809519802728502553479046483352101863995199514775628947185442391094576616115942393 * (6044581436869715551059968 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))) = N3.frac (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321) (128395882823505386513075619304513404157349530465552714666409373627905782954989985061417576403239409368981113004148064830535100993522169129748650243920670517886976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (128395882823505386513075619304513404157349530465552714666409373627905782954989985061417576403239409368981113004148064830535100993522169129748650243920670517886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321 : Int) * (64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 : Int) = (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321 : Int) * 1 * 128395882823505386513075619304513404157349530465552714666409373627905782954989985061417576403239409368981113004148064830535100993522169129748650243920670517886976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2)))) = N3.frac (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321) (64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G035082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G035082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G035082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G035082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((687189348909 : Int) * 1099511627776 - (1374378697817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G035082F04LogUp - q11EdgeS004G035082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1374378697817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1374378697817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1374378697817 : Int) = (1 : Int) * 1099511627776 * (1374378697817 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G035082F04LogUp - q11EdgeS004G035082F04LogDown) / q11EdgeS004G035082F04LogDown) = N3.frac (1) (1374378697817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((608265708866837969871643269426578325659395679143287094144741808937470685737085087267984290500966391960359084972317858358643604804535308872 : Int) * 64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 - (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321 : Int) * 2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315) * (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) = (5515067418731649901797050006803392499398413920027779331970603098385402509851306330655985232236802531991119734417058924761056343082712810887255770664758995951015559 : Int) * 2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 * 64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) = N3.frac (5515067418731649901797050006803392499398413920027779331970603098385402509851306330655985232236802531991119734417058924761056343082712810887255770664758995951015559) (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G035082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5515067418731649901797050006803392499398413920027779331970603098385402509851306330655985232236802531991119734417058924761056343082712810887255770664758995951015559 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880) * (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 : Int) = (1739023493515040369738170823762640022585167554499808308107538003789581669240163057738771356598662931773047456064867749252937236587956405808072045748211308401094552190074194793771 : Int) * 24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) + ((q11EdgeS004G035082F04LogK : Rat) * L2.lo)) = N3.frac (1739023493515040369738170823762640022585167554499808308107538003789581669240163057738771356598662931773047456064867749252937236587956405808072045748211308401094552190074194793771) (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((608265708866837969871643269426578325659395679143287094144741808937470685737085087267984290500966391960359084972317858358643604804535308872 : Int) * 64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 + (51120520854673714072509911963027378841939476954107868240416188860381273788493576233807007643187857877769253335835303468650513186885452842775498339321 : Int) * 2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315) * (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) = (5515067418771012702855148766639225131609945001736072729225266156930522975273799911473125285936833927876374384982941249829649526753573706041157569353696129672292729 : Int) * 2725990509203835013831868408109806557690160463834774112905479586679502388995433816454959443281175459102783837261172301845004169716464429315 * 64197941411752693256537809652256702078674765232776357333204686813952891477494992530708788201619704684490556502074032415267550496761084564874325121960335258943488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) = N3.frac (5515067418771012702855148766639225131609945001736072729225266156930522975273799911473125285936833927876374384982941249829649526753573706041157569353696129672292729) (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1374378697817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5515067418771012702855148766639225131609945001736072729225266156930522975273799911473125285936833927876374384982941249829649526753573706041157569353696129672292729 : Int) * 1374378697817 + (1 : Int) * 24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880) * (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) = (5515067418788996252427608581114265258261450461461639054718763826914486796888879427624353587046603938703995272835921845670050096989035338097348312368078560928213369 : Int) * 24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 * 1374378697817 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) + ((q11EdgeS004G035082F04LogUp - q11EdgeS004G035082F04LogDown) / q11EdgeS004G035082F04LogDown)) = N3.frac (5515067418788996252427608581114265258261450461461639054718763826914486796888879427624353587046603938703995272835921845670050096989035338097348312368078560928213369) (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G035082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5515067418788996252427608581114265258261450461461639054718763826914486796888879427624353587046603938703995272835921845670050096989035338097348312368078560928213369 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880) * (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 : Int) = (1739023493516134164575247766426376302900220956923942636458551371473033870604756413281626193461302917188210304646314985360317876144322659462732892008464921925809611200766288554709 : Int) * 24716207443524786903767056716118830300289784614618897573283804423371863218835572124322883457623586303528864253298502479878006941253017557476615171954729074693242880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) + ((q11EdgeS004G035082F04LogUp - q11EdgeS004G035082F04LogDown) / q11EdgeS004G035082F04LogDown)) + ((q11EdgeS004G035082F04LogK : Rat) * L2.hi)) = N3.frac (1739023493516134164575247766426376302900220956923942636458551371473033870604756413281626193461302917188210304646314985360317876144322659462732892008464921925809611200766288554709) (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4055957183704 : Int) * 471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 ≤ (1739023493515040369738170823762640022585167554499808308107538003789581669240163057738771356598662931773047456064867749252937236587956405808072045748211308401094552190074194793771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346194753084547710057600686980510803693141388600908869072263435664061378864347422281426193657976175120500405040654602049540925583191657295162102213698657723863667911656835383296 rfl
  have hInt114 : (1739023493515040369738170823762640022585167554499808308107538003789581669240163057738771356598662931773047456064867749252937236587956405808072045748211308401094552190074194793771 : Int) * 1099511627776 < ((4055957183704 : Int)+1) * 471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125229491672623671010954319354153165352302806471625645799024948265608253452920417614258686744085026042388393735943421934948647728671623143768698642981813213736332088343164616703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) + ((q11EdgeS004G035082F04LogK : Rat) * L2.lo))) = N3.frac (4055957183704) 1099511627776 := root129_rdn_cert (4055957183704 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4055957183708 : Int)-1) * 471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 < (1739023493516134164575247766426376302900220956923942636458551371473033870604756413281626193461302917188210304646314985360317876144322659462732892008464921925809611200766288554709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134562160580487512814034643168311512283928516286479125226522505349621287150777707510590836942395367539897094993149456344266265118657856803502436789120584337023867334211019997183 rfl
  have hInt118 : (1739023493516134164575247766426376302900220956923942636458551371473033870604756413281626193461302917188210304646314985360317876144322659462732892008464921925809611200766288554709 : Int) * 1099511627776 ≤ (4055957183708 : Int) * 471424244757171381068555006334663969045444195072534514871288383929669632317267839895684880402061201162888798776598023984489573311863280438930800856680470937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336862084176683868254520363166352456761515678786055389644765878580048345166490132385094043459665833622991703783448567640223308193205423635428364067559886600576132665788980002816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) + ((q11EdgeS004G035082F04LogUp - q11EdgeS004G035082F04LogDown) / q11EdgeS004G035082F04LogDown)) + ((q11EdgeS004G035082F04LogK : Rat) * L2.hi))) = N3.frac (4055957183708) 1099511627776 := root129_rup_cert (4055957183708 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G035082F04LogPositive.lo = N3.frac (506994647963) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G035082F04LogPositive.hi = N3.frac (1013989295927) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4055957183704 : Int) * 137438953472 = (506994647963 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) + ((q11EdgeS004G035082F04LogK : Rat) * L2.lo))) = q11EdgeS004G035082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4055957183708 : Int) * 274877906944 = (1013989295927 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F04LogY * q11EdgeS004G035082F04LogP6) / ((1 : Rat) - (q11EdgeS004G035082F04LogY ^ 2))))) + ((q11EdgeS004G035082F04LogUp - q11EdgeS004G035082F04LogDown) / q11EdgeS004G035082F04LogDown)) + ((q11EdgeS004G035082F04LogK : Rat) * L2.hi))) = q11EdgeS004G035082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G035082F04LogValue : QI := ⟨((506994647963 : Rat) / 137438953472), ((1013989295927 : Rat) / 274877906944)⟩
theorem q11EdgeS004G035082F04LogValue_exact : logI q11EdgeS004G035082F04LogArgument = q11EdgeS004G035082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082F04LogArgument q11EdgeS004G035082F04LogK q11EdgeS004G035082F04LogPositive q11EdgeS004G035082F04LogValue q11EdgeS004G035082F04LogK_exact q11EdgeS004G035082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F04LogArgument = N3.frac (44452123327871540798091799874392303241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (44452123327871540798091799874392303241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44452123327871540798091799874392303240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F04LogPositive.lo = N3.frac (506994647963) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G035082F04LogPositive.hi = N3.frac (1013989295927) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G035082F04LogValue.lo = N3.frac (506994647963) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G035082F04LogValue.hi = N3.frac (1013989295927) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (506994647963 : Int) * 137438953472 = (506994647963 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G035082F04LogPositive.lo = q11EdgeS004G035082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1013989295927 : Int) * 274877906944 = (1013989295927 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G035082F04LogPositive.hi = q11EdgeS004G035082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082F04AtanMagnitude : Rat := ((6582849694088352829 : Rat) / 1057456019375000000)
def q11EdgeS004G035082F04AtanReduced : Rat := ((1057456019375000000 : Rat) / 6582849694088352829)
def q11EdgeS004G035082F04AtanRatio : Rat := ((-2353025616588352829 : Rat) / 27388854795728411316)
def q11EdgeS004G035082F04AtanDown : Rat := ((-94461015081 : Rat) / 1099511627776)
def q11EdgeS004G035082F04AtanUp : Rat := ((-11807626885 : Rat) / 137438953472)
def q11EdgeS004G035082F04AtanIndex : Nat := 1
theorem q11EdgeS004G035082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082F04AtanArgument = q11EdgeS004G035082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082F04AtanArgument = N3.frac (6582849694088352829) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (6582849694088352829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6582849694088352829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082F04AtanMagnitude = N3.frac (6582849694088352829) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6582849694088352829 : Int) * 1057456019375000000 = (6582849694088352829 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082F04AtanArgument = q11EdgeS004G035082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082F04AtanMagnitude = q11EdgeS004G035082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G035082F04AtanMagnitude = N3.frac (6582849694088352829) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (1 : Int) * 1057456019375000000 < (6582849694088352829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5525393674713352828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1057456019375000000 * (6582849694088352829 : Int) = (1057456019375000000 : Int) * 1 * (6582849694088352829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082F04AtanMagnitude) = N3.frac (1057456019375000000) (6582849694088352829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082F04AtanReduced = N3.frac (1057456019375000000) (6582849694088352829) := rfl
  have hInt14 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057456019375000000 : Int) * 6582849694088352829 = (1057456019375000000 : Int) * 6582849694088352829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082F04AtanMagnitude) = q11EdgeS004G035082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082F04AtanIndex_exact : atIdx q11EdgeS004G035082F04AtanReduced = q11EdgeS004G035082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G035082F04AtanReduced = N3.frac (1057456019375000000) (6582849694088352829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6582849694088352829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6582849694088352828 rfl
  have hInt12 : (1 : Int) * 6582849694088352829 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1876798460911647171 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6582849694088352829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6582849694088352828 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1057456019375000000 : Int) * 8 < (3 : Int) * 6582849694088352829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11288900927265058486 rfl
  have hBridge25 : q11EdgeS004G035082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G035082F04AtanIndex]
theorem q11EdgeS004G035082F04AtanRatio_exact : (q11EdgeS004G035082F04AtanReduced - (q11EdgeS004G035082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082F04AtanReduced * ((q11EdgeS004G035082F04AtanIndex : Rat) / 4)) = q11EdgeS004G035082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G035082F04AtanReduced = N3.frac (1057456019375000000) (6582849694088352829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G035082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G035082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26331398776353411316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1057456019375000000 : Int) * 4 - (1 : Int) * 6582849694088352829) * (26331398776353411316 : Int) = (-2353025616588352829 : Int) * 6582849694088352829 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082F04AtanReduced - ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2353025616588352829) (26331398776353411316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057456019375000000 : Int) * (1 : Int) * (6582849694088352829 : Int) = (264364004843750000 : Int) * 6582849694088352829 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082F04AtanReduced * ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (264364004843750000) (6582849694088352829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6582849694088352829 + (264364004843750000 : Int) * 1) * (6582849694088352829 : Int) = (6847213698932102829 : Int) * 1 * 6582849694088352829 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082F04AtanReduced * ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6847213698932102829) (6582849694088352829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26331398776353411316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6582849694088352829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27388854795728411316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6847213698932102829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2353025616588352829 : Int) * 6582849694088352829 * (27388854795728411316 : Int) = (-2353025616588352829 : Int) * 26331398776353411316 * (6847213698932102829 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082F04AtanReduced - ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F04AtanReduced * ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2353025616588352829) (27388854795728411316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082F04AtanRatio = N3.frac (-2353025616588352829) (27388854795728411316) := rfl
  have hInt35 : (27388854795728411316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (27388854795728411316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2353025616588352829 : Int) * 27388854795728411316 = (-2353025616588352829 : Int) * 27388854795728411316 := rfl
  have hBridge38 : ((q11EdgeS004G035082F04AtanReduced - ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F04AtanReduced * ((q11EdgeS004G035082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082F04AtanDown_exact : rdn q11EdgeS004G035082F04AtanRatio = q11EdgeS004G035082F04AtanDown := by
  have hBridge1 : q11EdgeS004G035082F04AtanRatio = N3.frac (-2353025616588352829) (27388854795728411316) := rfl
  have hInt2 : 0 < (27388854795728411316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-94461015081 : Int) * 27388854795728411316 ≤ (-2353025616588352829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16934748964442478292 rfl
  have hInt4 : (-2353025616588352829 : Int) * 1099511627776 < ((-94461015081 : Int)+1) * 27388854795728411316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10454105831285933023 rfl
  have hBridge5 : (rdn q11EdgeS004G035082F04AtanRatio) = N3.frac (-94461015081) 1099511627776 := root129_rdn_cert (-94461015081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94461015081 : Int) * 1099511627776 = (-94461015081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082F04AtanRatio) = q11EdgeS004G035082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082F04AtanUp_exact : rup q11EdgeS004G035082F04AtanRatio = q11EdgeS004G035082F04AtanUp := by
  have hBridge1 : q11EdgeS004G035082F04AtanRatio = N3.frac (-2353025616588352829) (27388854795728411316) := rfl
  have hInt2 : 0 < (27388854795728411316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-94461015080 : Int)-1) * 27388854795728411316 < (-2353025616588352829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16934748964442478291 rfl
  have hInt4 : (-2353025616588352829 : Int) * 1099511627776 ≤ (-94461015080 : Int) * 27388854795728411316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10454105831285933024 rfl
  have hBridge5 : (rup q11EdgeS004G035082F04AtanRatio) = N3.frac (-94461015080) 1099511627776 := root129_rup_cert (-94461015080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F04AtanUp = N3.frac (-11807626885) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94461015080 : Int) * 137438953472 = (-11807626885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082F04AtanRatio) = q11EdgeS004G035082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082F04AtanH0 : Rat := ((991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G035082F04AtanH1 : Rat := ((818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G035082F04AtanH2 : Rat := ((135334072096909067263523435069130606687444630114841484304974922789184060877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G035082F04AtanH3 : Rat := ((15984785667234457421975024362532328061404165702375 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G035082F04AtanH4 : Rat := ((13217878065429724736838887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F04AtanP1 : Rat := ((8922883370132909436561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082F04AtanP2 : Rat := ((79617847636994427702430098699466962483506721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082F04AtanP3 : Rat := ((710420768645913338998313310918359021597129792948846773543566626481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082F04AtanP4 : Rat := ((6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082F04AtanP5 : Rat := ((56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082F04AtanP6 : Rat := ((504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082F04AtanH6_exact : hsum (-q11EdgeS004G035082F04AtanDown ^ 2) 6 0 = q11EdgeS004G035082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge8 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (-8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082F04AtanH5_exact : hsum (-q11EdgeS004G035082F04AtanDown ^ 2) 5 1 = q11EdgeS004G035082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge8 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (-8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8922883370132909436561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH6)) = q11EdgeS004G035082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F04AtanDown ^ 2) 5 0 q11EdgeS004G035082F04AtanH6 q11EdgeS004G035082F04AtanH5 q11EdgeS004G035082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78505f2430e7c480 : q11EdgeS004G035082F04AtanH4 = N3.frac (13217878065429724736838887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanH4_exact : hsum (-q11EdgeS004G035082F04AtanDown ^ 2) 4 2 = q11EdgeS004G035082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge8 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (-8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F04AtanH4 = N3.frac (13217878065429724736838887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78505f2430e7c480
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8922883370132909436561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8922883370132909436561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH5) = N3.frac (-8922883370132909436561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8922883370132909436561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217878065429724736838887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH5)) = N3.frac (13217878065429724736838887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217878065429724736838887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217878065429724736838887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH5)) = q11EdgeS004G035082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F04AtanDown ^ 2) 4 1 q11EdgeS004G035082F04AtanH5 q11EdgeS004G035082F04AtanH4 q11EdgeS004G035082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8581107a4c99203 : q11EdgeS004G035082F04AtanH3 = N3.frac (15984785667234457421975024362532328061404165702375) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanH3_exact : hsum (-q11EdgeS004G035082F04AtanDown ^ 2) 3 3 = q11EdgeS004G035082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge8 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (-8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F04AtanH3 = N3.frac (15984785667234457421975024362532328061404165702375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8581107a4c99203
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F04AtanH4 = N3.frac (13217878065429724736838887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78505f2430e7c480
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8922883370132909436561 : Int) * (13217878065429724736838887 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13104620486496382609358399620969307830156038623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH4) = N3.frac (-13104620486496382609358399620969307830156038623) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13104620486496382609358399620969307830156038623 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15984785667234457421975024362532328061404165702375 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH4)) = N3.frac (15984785667234457421975024362532328061404165702375) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15984785667234457421975024362532328061404165702375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15984785667234457421975024362532328061404165702375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH4)) = q11EdgeS004G035082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F04AtanDown ^ 2) 3 2 q11EdgeS004G035082F04AtanH4 q11EdgeS004G035082F04AtanH3 q11EdgeS004G035082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6ae46c0cb976974c : q11EdgeS004G035082F04AtanH2 = N3.frac (135334072096909067263523435069130606687444630114841484304974922789184060877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanH2_exact : hsum (-q11EdgeS004G035082F04AtanDown ^ 2) 2 4 = q11EdgeS004G035082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge8 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (-8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F04AtanH2 = N3.frac (135334072096909067263523435069130606687444630114841484304974922789184060877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ae46c0cb976974c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F04AtanH3 = N3.frac (15984785667234457421975024362532328061404165702375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8581107a4c99203
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8922883370132909436561 : Int) * (15984785667234457421975024362532328061404165702375 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-142630378205305222878094497614823806254325988916235094077750942069532375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH3) = N3.frac (-142630378205305222878094497614823806254325988916235094077750942069532375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-142630378205305222878094497614823806254325988916235094077750942069532375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135334072096909067263523435069130606687444630114841484304974922789184060877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH3)) = N3.frac (135334072096909067263523435069130606687444630114841484304974922789184060877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135334072096909067263523435069130606687444630114841484304974922789184060877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135334072096909067263523435069130606687444630114841484304974922789184060877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH3)) = q11EdgeS004G035082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F04AtanDown ^ 2) 2 3 q11EdgeS004G035082F04AtanH3 q11EdgeS004G035082F04AtanH2 q11EdgeS004G035082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b22ce0efec31e074 : q11EdgeS004G035082F04AtanH1 = N3.frac (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanH1_exact : hsum (-q11EdgeS004G035082F04AtanDown ^ 2) 1 5 = q11EdgeS004G035082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge8 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (-8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F04AtanH1 = N3.frac (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b22ce0efec31e074
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F04AtanH2 = N3.frac (135334072096909067263523435069130606687444630114841484304974922789184060877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ae46c0cb976974c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8922883370132909436561 : Int) * (135334072096909067263523435069130606687444630114841484304974922789184060877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1207570141325878119957810602303267240632067894866468634912425381225447614345595847606083993523997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH2) = N3.frac (-1207570141325878119957810602303267240632067894866468634912425381225447614345595847606083993523997) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1207570141325878119957810602303267240632067894866468634912425381225447614345595847606083993523997 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH2)) = N3.frac (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH2)) = q11EdgeS004G035082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F04AtanDown ^ 2) 1 4 q11EdgeS004G035082F04AtanH2 q11EdgeS004G035082F04AtanH1 q11EdgeS004G035082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ad6c7d62ccfb016 : q11EdgeS004G035082F04AtanH0 = N3.frac (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanH0_exact : hsum (-q11EdgeS004G035082F04AtanDown ^ 2) 0 6 = q11EdgeS004G035082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge8 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (-8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F04AtanH0 = N3.frac (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ad6c7d62ccfb016
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F04AtanH1 = N3.frac (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b22ce0efec31e074
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8922883370132909436561 : Int) * (818732298405572747362209925068367762400145037422711910524873742867878251582509824216022151490009769 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2435150936677926610412950499785297646763001409570561121557285597065977257723495328014048176806875848883624571672725254803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH1) = N3.frac (-2435150936677926610412950499785297646763001409570561121557285597065977257723495328014048176806875848883624571672725254803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2435150936677926610412950499785297646763001409570561121557285597065977257723495328014048176806875848883624571672725254803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH1)) = N3.frac (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F04AtanDown ^ 2)) * q11EdgeS004G035082F04AtanH1)) = q11EdgeS004G035082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F04AtanDown ^ 2) 0 5 q11EdgeS004G035082F04AtanH1 q11EdgeS004G035082F04AtanH0 q11EdgeS004G035082F04AtanH1_exact hBridge33
theorem q11EdgeS004G035082F04AtanP0_exact : (q11EdgeS004G035082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_05af468c5d361978 : q11EdgeS004G035082F04AtanP1 = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanP1_exact : (q11EdgeS004G035082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G035082F04AtanP1 = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05af468c5d361978
  have hBridge2 : q11EdgeS004G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge10 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8922883370132909436561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04AtanP0 * (q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8922883370132909436561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8922883370132909436561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F04AtanP0 * (q11EdgeS004G035082F04AtanDown ^ 2)) = q11EdgeS004G035082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04AtanDown ^ 2) 0 q11EdgeS004G035082F04AtanP0 q11EdgeS004G035082F04AtanP1 q11EdgeS004G035082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a15c28b539ea7033 : q11EdgeS004G035082F04AtanP2 = N3.frac (79617847636994427702430098699466962483506721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanP2_exact : (q11EdgeS004G035082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G035082F04AtanP2 = N3.frac (79617847636994427702430098699466962483506721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a15c28b539ea7033
  have hBridge2 : q11EdgeS004G035082F04AtanP1 = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05af468c5d361978
  have hBridge3 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge10 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8922883370132909436561 : Int) * (8922883370132909436561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (79617847636994427702430098699466962483506721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04AtanP1 * (q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (79617847636994427702430098699466962483506721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79617847636994427702430098699466962483506721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (79617847636994427702430098699466962483506721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F04AtanP1 * (q11EdgeS004G035082F04AtanDown ^ 2)) = q11EdgeS004G035082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04AtanDown ^ 2) 1 q11EdgeS004G035082F04AtanP1 q11EdgeS004G035082F04AtanP2 q11EdgeS004G035082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a93ecbbcd054a462 : q11EdgeS004G035082F04AtanP3 = N3.frac (710420768645913338998313310918359021597129792948846773543566626481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanP3_exact : (q11EdgeS004G035082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G035082F04AtanP3 = N3.frac (710420768645913338998313310918359021597129792948846773543566626481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a93ecbbcd054a462
  have hBridge2 : q11EdgeS004G035082F04AtanP2 = N3.frac (79617847636994427702430098699466962483506721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a15c28b539ea7033
  have hBridge3 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge10 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79617847636994427702430098699466962483506721 : Int) * (8922883370132909436561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (710420768645913338998313310918359021597129792948846773543566626481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04AtanP2 * (q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (710420768645913338998313310918359021597129792948846773543566626481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (710420768645913338998313310918359021597129792948846773543566626481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (710420768645913338998313310918359021597129792948846773543566626481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F04AtanP2 * (q11EdgeS004G035082F04AtanDown ^ 2)) = q11EdgeS004G035082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04AtanDown ^ 2) 2 q11EdgeS004G035082F04AtanP2 q11EdgeS004G035082F04AtanP3 q11EdgeS004G035082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f54d0c118efe6b3 : q11EdgeS004G035082F04AtanP4 = N3.frac (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanP4_exact : (q11EdgeS004G035082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G035082F04AtanP4 = N3.frac (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f54d0c118efe6b3
  have hBridge2 : q11EdgeS004G035082F04AtanP3 = N3.frac (710420768645913338998313310918359021597129792948846773543566626481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a93ecbbcd054a462
  have hBridge3 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge10 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (710420768645913338998313310918359021597129792948846773543566626481 : Int) * (8922883370132909436561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04AtanP3 * (q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F04AtanP3 * (q11EdgeS004G035082F04AtanDown ^ 2)) = q11EdgeS004G035082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04AtanDown ^ 2) 3 q11EdgeS004G035082F04AtanP3 q11EdgeS004G035082F04AtanP4 q11EdgeS004G035082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de2d537a2a9d07d8 : q11EdgeS004G035082F04AtanP5 = N3.frac (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanP5_exact : (q11EdgeS004G035082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G035082F04AtanP5 = N3.frac (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de2d537a2a9d07d8
  have hBridge2 : q11EdgeS004G035082F04AtanP4 = N3.frac (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f54d0c118efe6b3
  have hBridge3 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge10 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6339001662347659175091183176844565151782005776265993887445664437280714722681953252171841 : Int) * (8922883370132909436561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04AtanP4 * (q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F04AtanP4 * (q11EdgeS004G035082F04AtanDown ^ 2)) = q11EdgeS004G035082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04AtanDown ^ 2) 4 q11EdgeS004G035082F04AtanP4 q11EdgeS004G035082F04AtanP5 q11EdgeS004G035082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc1fbb6c6056f41e : q11EdgeS004G035082F04AtanP6 = N3.frac (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanP6_exact : (q11EdgeS004G035082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G035082F04AtanP6 = N3.frac (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cc1fbb6c6056f41e
  have hBridge2 : q11EdgeS004G035082F04AtanP5 = N3.frac (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de2d537a2a9d07d8
  have hBridge3 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94461015081 : Int) * (-94461015081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8922883370132909436561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F04AtanDown ^ 2) = (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanDown) := pow_two q11EdgeS004G035082F04AtanDown
  have hBridge10 : (q11EdgeS004G035082F04AtanDown ^ 2) = N3.frac (8922883370132909436561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56562172516206796351150906351748770669550438382486179387632531660057570732594217389704572214733270936860078801 : Int) * (8922883370132909436561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F04AtanP5 * (q11EdgeS004G035082F04AtanDown ^ 2)) = N3.frac (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F04AtanP5 * (q11EdgeS004G035082F04AtanDown ^ 2)) = q11EdgeS004G035082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F04AtanDown ^ 2) 5 q11EdgeS004G035082F04AtanP5 q11EdgeS004G035082F04AtanP6 q11EdgeS004G035082F04AtanP5_exact hBridge19
def q11EdgeS004G035082F04AtanSeries : QI := ⟨((-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681 : Rat) / (5005 * 2 ^ 520)), ((-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G035082F04AtanShifted : QI := ⟨((260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711 : Rat) / (477313995361328125 * 2 ^ 520)), ((260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G035082F04AtanPositive : QI := ⟨((2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G035082F04AtanValue : QI := ⟨((193997696995 : Rat) / 137438953472), ((775990787981 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2302d4c0744bf31a : q11EdgeS004G035082F04AtanSeries.lo = N3.frac (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4139990d4f255dcf : q11EdgeS004G035082F04AtanSeries.hi = N3.frac (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanSeries_exact : atser q11EdgeS004G035082F04AtanRatio = q11EdgeS004G035082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082F04AtanRatio q11EdgeS004G035082F04AtanDown q11EdgeS004G035082F04AtanUp q11EdgeS004G035082F04AtanH0 q11EdgeS004G035082F04AtanP6 q11EdgeS004G035082F04AtanSeries
    q11EdgeS004G035082F04AtanDown_exact q11EdgeS004G035082F04AtanUp_exact q11EdgeS004G035082F04AtanH0_exact q11EdgeS004G035082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F04AtanDown = N3.frac (-94461015081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082F04AtanUp = N3.frac (-11807626885) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G035082F04AtanH0 = N3.frac (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ad6c7d62ccfb016
  have hBridge7 : q11EdgeS004G035082F04AtanP6 = N3.frac (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cc1fbb6c6056f41e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-94461015081 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94461015080 rfl
  have hBridge11 : q11EdgeS004G035082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-94461015081 : Int) * (991731052126781880407115930721374273970173728829680491318246566671083357218760364604399412836046189253939096637835059694957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-93679921871243940329134116351587086502542006343170453370824378504793676972849433017021231534853304063528921146162053969035868436646517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanH0) = N3.frac (-93679921871243940329134116351587086502542006343170453370824378504793676972849433017021231534853304063528921146162053969035868436646517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082F04AtanDown) = N3.frac (94461015081) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94461015081) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (94461015081 : Int) * (504697668523450325122456227590436813892370777206009980797329886733306002927115905019651238058919955083518852093451069049934970443361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (47674254077739180163546690886182620168464826296500599839933098835246840167486125647896239199643959043716116902147289854861479585119612677327241 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082F04AtanDown) * q11EdgeS004G035082F04AtanP6) = N3.frac (47674254077739180163546690886182620168464826296500599839933098835246840167486125647896239199643959043716116902147289854861479585119612677327241) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (47674254077739180163546690886182620168464826296500599839933098835246840167486125647896239199643959043716116902147289854861479585119612677327241 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (47674254077739180163546690886182620168464826296500599839933098835246840167486125647896239199643959043716116902147289854861479585119612677327241 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082F04AtanDown) * q11EdgeS004G035082F04AtanP6) / (13 : Rat)) = N3.frac (47674254077739180163546690886182620168464826296500599839933098835246840167486125647896239199643959043716116902147289854861479585119612677327241) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-93679921871243940329134116351587086502542006343170453370824378504793676972849433017021231534853304063528921146162053969035868436646517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (47674254077739180163546690886182620168464826296500599839933098835246840167486125647896239199643959043716116902147289854861479585119612677327241 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanH0) - (((-q11EdgeS004G035082F04AtanDown) * q11EdgeS004G035082F04AtanP6) / (13 : Rat))) = N3.frac (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-93679921871243940329134116351587086502542006343170453370824378504793676972849433017021231534853304063528921146162053969035868436646517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (47674254077739180163546690886182620168464826296500599839933098835246840167486125647896239199643959043716116902147289854861479585119612677327241 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1472276992285145725718994984397556432388243765588092061756224451809850153450232767857983762330007722482507722369527592045161322831117636864696943485574463269111 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanH0) + (((-q11EdgeS004G035082F04AtanDown) * q11EdgeS004G035082F04AtanP6) / (13 : Rat))) = N3.frac (-1472276992285145725718994984397556432388243765588092061756224451809850153450232767857983762330007722482507722369527592045161322831117636864696943485574463269111) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11807626885 : Int) * 1099511627776 - (-94461015081 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G035082F04AtanUp - q11EdgeS004G035082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1472276992285145725718994984397556432388243765588092061756224451809850153450232767857983762330007722482507722369527592045161322831117636864696943485574463269111 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanH0) + (((-q11EdgeS004G035082F04AtanDown) * q11EdgeS004G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F04AtanUp - q11EdgeS004G035082F04AtanDown)) = N3.frac (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082F04AtanSeries.lo = N3.frac (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2302d4c0744bf31a
  have hBridge53 : q11EdgeS004G035082F04AtanSeries.hi = N3.frac (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4139990d4f255dcf
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanH0) - (((-q11EdgeS004G035082F04AtanDown) * q11EdgeS004G035082F04AtanP6) / (13 : Rat))) = q11EdgeS004G035082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082F04AtanDown * q11EdgeS004G035082F04AtanH0) + (((-q11EdgeS004G035082F04AtanDown) * q11EdgeS004G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F04AtanUp - q11EdgeS004G035082F04AtanDown)) = q11EdgeS004G035082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_df47db90be942030 : q11EdgeS004G035082F04AtanShifted.lo = N3.frac (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce96cba230657d80 : q11EdgeS004G035082F04AtanShifted.hi = N3.frac (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanShifted_exact : atanS q11EdgeS004G035082F04AtanReduced = q11EdgeS004G035082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082F04AtanReduced q11EdgeS004G035082F04AtanRatio q11EdgeS004G035082F04AtanIndex q11EdgeS004G035082F04AtanSeries q11EdgeS004G035082F04AtanShifted
    q11EdgeS004G035082F04AtanIndex_exact q11EdgeS004G035082F04AtanRatio_exact q11EdgeS004G035082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082F04AtanSeries.lo = N3.frac (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2302d4c0744bf31a
  have hBridge9 : q11EdgeS004G035082F04AtanSeries.hi = N3.frac (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4139990d4f255dcf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1472276992285182434894634843566282363340226126205621779672472757271726901936335907924912726646756602586691448217991253455175976244305880203977485587336005244681 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G035082F04AtanSeries.lo) = N3.frac (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1472276992269521374224663443279491538253128968227820328052186271199800072867307782305190835401305590436674945053872658254898682683525919746422105617616480938231 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G035082F04AtanSeries.hi) = N3.frac (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082F04AtanShifted.lo = N3.frac (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df47db90be942030
  have hBridge21 : q11EdgeS004G035082F04AtanShifted.hi = N3.frac (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce96cba230657d80
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G035082F04AtanSeries.lo) = q11EdgeS004G035082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G035082F04AtanSeries.hi) = q11EdgeS004G035082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6ce3ad45dfa003f5 : q11EdgeS004G035082F04AtanPositive.lo = N3.frac (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aae5b3282dfbd8de : q11EdgeS004G035082F04AtanPositive.hi = N3.frac (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F04AtanPositive_exact : atanP q11EdgeS004G035082F04AtanMagnitude = q11EdgeS004G035082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082F04AtanMagnitude q11EdgeS004G035082F04AtanReduced q11EdgeS004G035082F04AtanShifted q11EdgeS004G035082F04AtanPositive
    q11EdgeS004G035082F04AtanReduced_exact q11EdgeS004G035082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F04AtanMagnitude = N3.frac (6582849694088352829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (1 : Int) * 1057456019375000000 < (6582849694088352829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5525393674713352828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082F04AtanShifted.lo = N3.frac (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df47db90be942030
  have hBridge24 : q11EdgeS004G035082F04AtanShifted.hi = N3.frac (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce96cba230657d80
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (260949107518393658235410469711946597394003157718337667888487928548975426186797193678649657073172480271821704043250826868206952392550891556979439020012716666710515963326705337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F04AtanShifted.hi) = N3.frac (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (260949107516900103099270627432918226850467775306647544838492505255943345284406960139741124465297010998169635507862912663806063797037135553405909250147861271514370618440208711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F04AtanShifted.lo) = N3.frac (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082F04AtanPositive.lo = N3.frac (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ce3ad45dfa003f5
  have hBridge46 : q11EdgeS004G035082F04AtanPositive.hi = N3.frac (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae5b3282dfbd8de
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F04AtanShifted.hi) = q11EdgeS004G035082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F04AtanShifted.lo) = q11EdgeS004G035082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082F04AtanValue_exact : atanI q11EdgeS004G035082F04AtanArgument = q11EdgeS004G035082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082F04AtanArgument q11EdgeS004G035082F04AtanMagnitude q11EdgeS004G035082F04AtanPositive q11EdgeS004G035082F04AtanValue
    q11EdgeS004G035082F04AtanMagnitude_exact q11EdgeS004G035082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F04AtanArgument = N3.frac (6582849694088352829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (6582849694088352829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6582849694088352829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F04AtanPositive.lo = N3.frac (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ce3ad45dfa003f5
  have hBridge10 : q11EdgeS004G035082F04AtanPositive.hi = N3.frac (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae5b3282dfbd8de
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1551981575960 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261924918423574970233906953813904767215170642651117009229462482771196975453737957249544569568674997592248643060863260220919152740613210269815099739635486230328577462766665728 rfl
  have hInt13 : (2312536778977217111761586044495319897820378266051876394099043441081315368722614101055639892671259447671142387734288405844040738214086007932698757866500054904787808451356184903 : Int) * 1099511627776 < ((1551981575960 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1376407080828444035707694489448308608469258701393436917906924846960917989646801657469532111640440033061770142344980555319194084160602428953375828318847201769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G035082F04AtanPositive.lo) = N3.frac (1551981575960) 1099511627776 := root129_rdn_cert (1551981575960 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1551981575962 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 265774167088704650350173952945867673246124746065902407205361764082403314252206897095518142911337684132097160147414110283279062364884709859825586765517384579257458715938258943 rfl
  have hInt17 : (2312536778978710666905917546770608363393621655679877584027461011094570219260686271243209000104637615018389839675721895201711720736628983013972853820870988496099908436535094969 : Int) * 1099511627776 ≤ (1551981575962 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1372557832163314355591427490316345702438304597978651519931025565649711650848332717623558538297777346521921625258429705256834174536330929363365341292965303420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G035082F04AtanPositive.hi) = N3.frac (1551981575962) 1099511627776 := root129_rup_cert (1551981575962 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082F04AtanValue.lo = N3.frac (193997696995) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G035082F04AtanValue.hi = N3.frac (775990787981) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1551981575960 : Int) * 137438953472 = (193997696995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082F04AtanPositive.lo) = q11EdgeS004G035082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551981575962 : Int) * 549755813888 = (775990787981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082F04AtanPositive.hi) = q11EdgeS004G035082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082F04 : EV := ⟨⟨((919322792951 : Rat) / 137438953472), ((919322792953 : Rat) / 137438953472)⟩, ⟨((506994647963 : Rat) / 274877906944), ((1013989295927 : Rat) / 549755813888)⟩, ⟨((193997696995 : Rat) / 137438953472), ((775990787981 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G035082F04AtU_exact : edge q11EdgeS004G035082F04U q11EdgeS004G035082Y = q11EdgeS004G035082F04 := by
  refine q11Edge082_exact q11EdgeS004G035082F04U q11EdgeS004G035082Y q11EdgeS004G035082F04LogArgument q11EdgeS004G035082F04AtanArgument q11EdgeS004G035082F04LogValue q11EdgeS004G035082F04AtanValue q11EdgeS004G035082F04
    q11EdgeS004G035082F04LogArgument_exact q11EdgeS004G035082F04AtanArgument_exact q11EdgeS004G035082F04LogValue_exact q11EdgeS004G035082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F04U = N3.frac (6582849694088352829) (1054187765894605000) := rfl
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
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (6582849694088352829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6582849694088352829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082F04LogValue.lo = N3.frac (506994647963) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G035082F04LogValue.hi = N3.frac (1013989295927) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (506994647963 : Int) * (274877906944 : Int) = (506994647963 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.lo) = N3.frac (506994647963) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1013989295927 : Int) * (549755813888 : Int) = (1013989295927 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.hi) = N3.frac (1013989295927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082F04AtanValue.lo = N3.frac (193997696995) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G035082F04AtanValue.hi = N3.frac (775990787981) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((506994647963 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (232116741019 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.lo) - (1 : Rat)) = N3.frac (232116741019) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6582849694088352829 : Int) * (232116741019 : Int) * (289772926615080490101637120000 : Int) = (1527989617609709568913288992751 : Int) * 1054187765894605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.lo) - (1 : Rat))) = N3.frac (1527989617609709568913288992751) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (193997696995 : Int) * (3622161582688506126270464 : Int) = (5128600810806252481953125 : Int) * 210837553178921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.lo) = N3.frac (5128600810806252481953125) (3622161582688506126270464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1527989617609709568913288992751 : Int) * 3622161582688506126270464 + (5128600810806252481953125 : Int) * 289772926615080490101637120000) * (289772926615080490101637120000 : Int) = (1938277682474209767469538992751 : Int) * 289772926615080490101637120000 * 3622161582688506126270464 := rfl
  have hBridge57 : ((q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.lo)) = N3.frac (1938277682474209767469538992751) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1013989295927 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (464233482039 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.hi) - (1 : Rat)) = N3.frac (464233482039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6582849694088352829 : Int) * (464233482039 : Int) * (579545853230160980203274240000 : Int) = (3055979235226001987520666338331 : Int) * 1054187765894605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.hi) - (1 : Rat))) = N3.frac (3055979235226001987520666338331) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (775990787981 : Int) * (14488646330754024505081856 : Int) = (20514403243251446328296875 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.hi) = N3.frac (20514403243251446328296875) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3055979235226001987520666338331 : Int) * 14488646330754024505081856 + (20514403243251446328296875 : Int) * 579545853230160980203274240000) * (579545853230160980203274240000 : Int) = (3876555364956059840652541338331 : Int) * 579545853230160980203274240000 * 14488646330754024505081856 := rfl
  have hBridge77 : ((q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.hi)) = N3.frac (3876555364956059840652541338331) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (289772926615080490101637120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7354582343608 : Int) * 289772926615080490101637120000 ≤ (1938277682474209767469538992751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223579162455694288787945291776 rfl
  have hInt80 : (1938277682474209767469538992751 : Int) * 1099511627776 < ((7354582343608 : Int)+1) * 289772926615080490101637120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66193764159386201313691828223 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.lo))) = N3.frac (7354582343608) 1099511627776 := root129_rdn_cert (7354582343608 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (579545853230160980203274240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7354582343624 : Int)-1) * 579545853230160980203274240000 < (3876555364956059840652541338331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154575498175337982063181561855 rfl
  have hInt84 : (3876555364956059840652541338331 : Int) * 1099511627776 ≤ (7354582343624 : Int) * 579545853230160980203274240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424970355054822998140092678144 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.hi))) = N3.frac (7354582343624) 1099511627776 := root129_rup_cert (7354582343624 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082F04.g.lo = N3.frac (919322792951) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7354582343608 : Int) * 137438953472 = (919322792951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.lo))) = q11EdgeS004G035082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082F04.g.hi = N3.frac (919322792953) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7354582343624 : Int) * 137438953472 = (919322792953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F04AtanValue.hi))) = q11EdgeS004G035082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082F04.l.lo = N3.frac (506994647963) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (506994647963 : Int) * 274877906944 = (506994647963 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.lo) = q11EdgeS004G035082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082F04.l.hi = N3.frac (1013989295927) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1013989295927 : Int) * 549755813888 = (1013989295927 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F04LogValue.hi) = q11EdgeS004G035082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082F04.a.lo = N3.frac (193997696995) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (193997696995 : Int) * 137438953472 = (193997696995 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G035082F04AtanValue.lo = q11EdgeS004G035082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082F04.a.hi = N3.frac (775990787981) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (775990787981 : Int) * 549755813888 = (775990787981 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G035082F04AtanValue.hi = q11EdgeS004G035082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082F04_exact : edge (q11EdgeS004G035082X + frequencyEdge 4) q11EdgeS004G035082Y = q11EdgeS004G035082F04 := by
  rw [q11EdgeS004G035082F04U_exact]
  exact q11EdgeS004G035082F04AtU_exact

end Li2Lean.P0.Q11Data
end
