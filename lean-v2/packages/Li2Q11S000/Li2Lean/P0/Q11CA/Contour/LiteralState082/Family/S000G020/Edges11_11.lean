/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082F02U : Rat := ((24534905093148088200949 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082F02LogArgument : Rat := ((601993984729039018848478085181774311404500601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082F02AtanArgument : Rat := ((24534905093148088200949 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082F02U_exact : q11EdgeS000G020082X + frequencyEdge 2 = q11EdgeS000G020082F02U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 2 + (5 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (24534905093148088200949 : Int) * 5001236315068554005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G020082X + frequencyEdge 2) = N3.frac (24534905093148088200949) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082F02U = N3.frac (24534905093148088200949) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24534905093148088200949 : Int) * 5001236315068554005000 = (24534905093148088200949 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X + frequencyEdge 2) = q11EdgeS000G020082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082F02LogArgument_exact : q11EdgeS000G020082F02U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082F02LogArgument := by
  have hBridge1 : q11EdgeS000G020082F02U = N3.frac (24534905093148088200949) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534905093148088200949 : Int) * (24534905093148088200949 : Int) * (25012364679160488783694082801601540025000000 : Int) = (601961567929783998560375585181774311404500601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082F02U * q11EdgeS000G020082F02U) = N3.frac (601961567929783998560375585181774311404500601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02U ^ 2) = (q11EdgeS000G020082F02U * q11EdgeS000G020082F02U) := pow_two q11EdgeS000G020082F02U
  have hBridge8 : (q11EdgeS000G020082F02U ^ 2) = N3.frac (601961567929783998560375585181774311404500601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((601961567929783998560375585181774311404500601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (601993984729039018848478085181774311404500601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082F02U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (601993984729039018848478085181774311404500601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082F02LogArgument = N3.frac (601993984729039018848478085181774311404500601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601993984729039018848478085181774311404500601 : Int) * 25012364679160488783694082801601540025000000 = (601993984729039018848478085181774311404500601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082F02U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082F02AtanArgument_exact : q11EdgeS000G020082F02U / q11EdgeS000G020082Y = q11EdgeS000G020082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G020082F02U = N3.frac (24534905093148088200949) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24534905093148088200949 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (24534905093148088200949 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082F02U / q11EdgeS000G020082Y) = N3.frac (24534905093148088200949) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082F02AtanArgument = N3.frac (24534905093148088200949) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24534905093148088200949 : Int) * 180046658550000000000 = (24534905093148088200949 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082F02U / q11EdgeS000G020082Y) = q11EdgeS000G020082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082F02LogK : Int := 5
def q11EdgeS000G020082F02LogDown : Rat := ((206741306547 : Rat) / 274877906944)
def q11EdgeS000G020082F02LogUp : Rat := ((826965226189 : Rat) / 1099511627776)
def q11EdgeS000G020082F02LogY : Rat := ((-68136600397 : Rat) / 481619213491)
theorem q11EdgeS000G020082F02LogK_exact : logRed q11EdgeS000G020082F02LogArgument = q11EdgeS000G020082F02LogK := by
  have hBridge1 : q11EdgeS000G020082F02LogArgument = N3.frac (601993984729039018848478085181774311404500601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1548066952913081729148233703649111695140599 : Int) * 601993984729039018848478085181774311404500601 + (37258652093296072342721909911821916331046803 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082F02LogArgument.num = (601993984729039018848478085181774311404500601 : Int) ∧ q11EdgeS000G020082F02LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (-1548066952913081729148233703649111695140599) (37258652093296072342721909911821916331046803) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601993984729039018848478085181774311404500601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601993984729039018848478085181774311404500601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601993984729039018848478085181774311404500601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400197834866567820539105324825624640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601993984729039018848478085181774311404500601 : Int) * 1 * (400197834866567820539105324825624640400000000 : Int) = (601993984729039018848478085181774311404500601 : Int) * 25012364679160488783694082801601540025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082F02LogArgument / pow2z (4 : Int)) = N3.frac (601993984729039018848478085181774311404500601) (400197834866567820539105324825624640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (400197834866567820539105324825624640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400197834866567820539105324825624640399999999 rfl
  have hInt41 : (4 : Int) * 400197834866567820539105324825624640400000000 < (601993984729039018848478085181774311404500601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205190614720845774389012956242824372613501802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G020082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G020082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601993984729039018848478085181774311404500601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G020082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G020082F02LogDown_exact : rdn (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK) = q11EdgeS000G020082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogArgument = N3.frac (601993984729039018848478085181774311404500601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800395669733135641078210649651249280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601993984729039018848478085181774311404500601 : Int) * 1 * (800395669733135641078210649651249280800000000 : Int) = (601993984729039018848478085181774311404500601 : Int) * 25012364679160488783694082801601540025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK) = N3.frac (601993984729039018848478085181774311404500601) (800395669733135641078210649651249280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800395669733135641078210649651249280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826965226188 : Int) * 800395669733135641078210649651249280800000000 ≤ (601993984729039018848478085181774311404500601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27916887581230451320473166679650987480293376 rfl
  have hInt18 : (601993984729039018848478085181774311404500601 : Int) * 1099511627776 < ((826965226188 : Int)+1) * 800395669733135641078210649651249280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772478782151905189757737482971598293319706623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK)) = N3.frac (826965226188) 1099511627776 := root129_rdn_cert (826965226188 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F02LogDown = N3.frac (206741306547) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826965226188 : Int) * 274877906944 = (206741306547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK)) = q11EdgeS000G020082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F02LogUp_exact : rup (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK) = q11EdgeS000G020082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogArgument = N3.frac (601993984729039018848478085181774311404500601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800395669733135641078210649651249280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601993984729039018848478085181774311404500601 : Int) * 1 * (800395669733135641078210649651249280800000000 : Int) = (601993984729039018848478085181774311404500601 : Int) * 25012364679160488783694082801601540025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK) = N3.frac (601993984729039018848478085181774311404500601) (800395669733135641078210649651249280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800395669733135641078210649651249280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826965226189 : Int)-1) * 800395669733135641078210649651249280800000000 < (601993984729039018848478085181774311404500601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27916887581230451320473166679650987480293375 rfl
  have hInt18 : (601993984729039018848478085181774311404500601 : Int) * 1099511627776 ≤ (826965226189 : Int) * 800395669733135641078210649651249280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772478782151905189757737482971598293319706624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK)) = N3.frac (826965226189) 1099511627776 := root129_rup_cert (826965226189 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F02LogUp = N3.frac (826965226189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826965226189 : Int) * 1099511627776 = (826965226189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082F02LogArgument / pow2z q11EdgeS000G020082F02LogK)) = q11EdgeS000G020082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F02LogY_exact : logCoordinate q11EdgeS000G020082F02LogDown = q11EdgeS000G020082F02LogY := by
  have hBridge1 : q11EdgeS000G020082F02LogDown = N3.frac (206741306547) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206741306547 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68136600397 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082F02LogDown - (1 : Rat)) = N3.frac (-68136600397) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206741306547 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481619213491 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082F02LogDown + (1 : Rat)) = N3.frac (481619213491) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68136600397 : Int) * 274877906944 * (481619213491 : Int) = (-68136600397 : Int) * 274877906944 * (481619213491 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082F02LogDown - (1 : Rat)) / (q11EdgeS000G020082F02LogDown + (1 : Rat))) = N3.frac (-68136600397) (481619213491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082F02LogDown = ((q11EdgeS000G020082F02LogDown - (1 : Rat)) / (q11EdgeS000G020082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082F02LogDown = N3.frac (-68136600397) (481619213491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt23 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68136600397 : Int) * 481619213491 = (-68136600397 : Int) * 481619213491 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082F02LogDown = q11EdgeS000G020082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082F02LogH0 : Rat := ((2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188 : Rat) / 2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465)
def q11EdgeS000G020082F02LogH1 : Rat := ((3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947 : Rat) / 10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265)
def q11EdgeS000G020082F02LogH2 : Rat := ((8774406785539874349713359677672832950322932062264368512480960839900603488 : Rat) / 43244020421060063522852838769783172354208105878788257977650717215065608065)
def q11EdgeS000G020082F02LogH3 : Rat := ((5410881879102258048411557782636525849156192577375 : Rat) / 37286228022238672046453885435989281867534429808773)
def q11EdgeS000G020082F02LogH4 : Rat := ((2593311101663527945496372 : Rat) / 22963749613565254204301019)
def q11EdgeS000G020082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F02LogP1 : Rat := ((4642596313660460557609 : Rat) / 231957066803689436407081)
def q11EdgeS000G020082F02LogP2 : Rat := ((21553700531613697468711143139391191207796881 : Rat) / 53804080840171243934276890961023494758346940561)
def q11EdgeS000G020082F02LogP3 : Rat := ((100065130633811260880182768363719982794389937541384019213671017529 : Rat) / 12480236773754708087403416672376095917520376876995168247518244506512441)
def q11EdgeS000G020082F02LogP4 : Rat := ((464562006606484584875842068121328314416993945475848396664071397018556500530085753328161 : Rat) / 2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721)
def q11EdgeS000G020082F02LogP5 : Rat := ((2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049 : Rat) / 671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401)
def q11EdgeS000G020082F02LogP6 : Rat := ((10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841 : Rat) / 155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481)
theorem q11EdgeS000G020082F02LogH6_exact : hsum (q11EdgeS000G020082F02LogY ^ 2) 6 0 = q11EdgeS000G020082F02LogH6 := by
  have hBridge1 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt2 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge6 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge8 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082F02LogH5_exact : hsum (q11EdgeS000G020082F02LogY ^ 2) 5 1 = q11EdgeS000G020082F02LogH5 := by
  have hBridge1 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt2 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge6 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge8 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4642596313660460557609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231957066803689436407081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH6)) = q11EdgeS000G020082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 5 0 q11EdgeS000G020082F02LogH6 q11EdgeS000G020082F02LogH5 q11EdgeS000G020082F02LogH6_exact hBridge32
theorem q11EdgeS000G020082F02LogH4_exact : hsum (q11EdgeS000G020082F02LogY ^ 2) 4 2 = q11EdgeS000G020082F02LogH4 := by
  have hBridge1 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt2 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge6 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge8 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogH4 = N3.frac (2593311101663527945496372) (22963749613565254204301019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2551527734840583800477891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4642596313660460557609 : Int) * (1 : Int) * (2551527734840583800477891 : Int) = (4642596313660460557609 : Int) * 231957066803689436407081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH5) = N3.frac (4642596313660460557609) (2551527734840583800477891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2551527734840583800477891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22963749613565254204301019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2551527734840583800477891 + (4642596313660460557609 : Int) * 9) * (22963749613565254204301019 : Int) = (2593311101663527945496372 : Int) * 9 * 2551527734840583800477891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH5)) = N3.frac (2593311101663527945496372) (22963749613565254204301019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22963749613565254204301019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22963749613565254204301019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2593311101663527945496372 : Int) * 22963749613565254204301019 = (2593311101663527945496372 : Int) * 22963749613565254204301019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH5)) = q11EdgeS000G020082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 4 1 q11EdgeS000G020082F02LogH5 q11EdgeS000G020082F02LogH4 q11EdgeS000G020082F02LogH5_exact hBridge32
theorem q11EdgeS000G020082F02LogH3_exact : hsum (q11EdgeS000G020082F02LogY ^ 2) 3 3 = q11EdgeS000G020082F02LogH3 := by
  have hBridge1 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt2 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge6 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge8 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogH3 = N3.frac (5410881879102258048411557782636525849156192577375) (37286228022238672046453885435989281867534429808773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F02LogH4 = N3.frac (2593311101663527945496372) (22963749613565254204301019) := rfl
  have hInt19 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22963749613565254204301019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5326604003176953149493412205141325981076347115539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4642596313660460557609 : Int) * (2593311101663527945496372 : Int) * (5326604003176953149493412205141325981076347115539 : Int) = (12039696560757842702592225356457124011406494548 : Int) * 231957066803689436407081 * 22963749613565254204301019 := rfl
  have hBridge23 : ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH4) = N3.frac (12039696560757842702592225356457124011406494548) (5326604003176953149493412205141325981076347115539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5326604003176953149493412205141325981076347115539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37286228022238672046453885435989281867534429808773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5326604003176953149493412205141325981076347115539 + (12039696560757842702592225356457124011406494548 : Int) * 7) * (37286228022238672046453885435989281867534429808773 : Int) = (5410881879102258048411557782636525849156192577375 : Int) * 7 * 5326604003176953149493412205141325981076347115539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH4)) = N3.frac (5410881879102258048411557782636525849156192577375) (37286228022238672046453885435989281867534429808773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37286228022238672046453885435989281867534429808773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37286228022238672046453885435989281867534429808773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5410881879102258048411557782636525849156192577375 : Int) * 37286228022238672046453885435989281867534429808773 = (5410881879102258048411557782636525849156192577375 : Int) * 37286228022238672046453885435989281867534429808773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH4)) = q11EdgeS000G020082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 3 2 q11EdgeS000G020082F02LogH4 q11EdgeS000G020082F02LogH3 q11EdgeS000G020082F02LogH4_exact hBridge32
theorem q11EdgeS000G020082F02LogH2_exact : hsum (q11EdgeS000G020082F02LogY ^ 2) 2 4 = q11EdgeS000G020082F02LogH2 := by
  have hBridge1 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt2 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge6 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge8 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogH2 = N3.frac (8774406785539874349713359677672832950322932062264368512480960839900603488) (43244020421060063522852838769783172354208105878788257977650717215065608065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F02LogH3 = N3.frac (5410881879102258048411557782636525849156192577375) (37286228022238672046453885435989281867534429808773) := rfl
  have hInt19 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37286228022238672046453885435989281867534429808773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8648804084212012704570567753956634470841621175757651595530143443013121613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4642596313660460557609 : Int) * (5410881879102258048411557782636525849156192577375 : Int) * (8648804084212012704570567753956634470841621175757651595530143443013121613 : Int) = (25120540265572329028558384743239695896262177301343383390163479377496375 : Int) * 231957066803689436407081 * 37286228022238672046453885435989281867534429808773 := rfl
  have hBridge23 : ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH3) = N3.frac (25120540265572329028558384743239695896262177301343383390163479377496375) (8648804084212012704570567753956634470841621175757651595530143443013121613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8648804084212012704570567753956634470841621175757651595530143443013121613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43244020421060063522852838769783172354208105878788257977650717215065608065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8648804084212012704570567753956634470841621175757651595530143443013121613 + (25120540265572329028558384743239695896262177301343383390163479377496375 : Int) * 5) * (43244020421060063522852838769783172354208105878788257977650717215065608065 : Int) = (8774406785539874349713359677672832950322932062264368512480960839900603488 : Int) * 5 * 8648804084212012704570567753956634470841621175757651595530143443013121613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH3)) = N3.frac (8774406785539874349713359677672832950322932062264368512480960839900603488) (43244020421060063522852838769783172354208105878788257977650717215065608065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43244020421060063522852838769783172354208105878788257977650717215065608065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43244020421060063522852838769783172354208105878788257977650717215065608065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8774406785539874349713359677672832950322932062264368512480960839900603488 : Int) * 43244020421060063522852838769783172354208105878788257977650717215065608065 = (8774406785539874349713359677672832950322932062264368512480960839900603488 : Int) * 43244020421060063522852838769783172354208105878788257977650717215065608065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH3)) = q11EdgeS000G020082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 2 3 q11EdgeS000G020082F02LogH3 q11EdgeS000G020082F02LogH2 q11EdgeS000G020082F02LogH3_exact hBridge32
theorem q11EdgeS000G020082F02LogH1_exact : hsum (q11EdgeS000G020082F02LogY ^ 2) 1 5 = q11EdgeS000G020082F02LogH1 := by
  have hBridge1 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt2 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge6 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge8 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogH1 = N3.frac (3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947) (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F02LogH2 = N3.frac (8774406785539874349713359677672832950322932062264368512480960839900603488) (43244020421060063522852838769783172354208105878788257977650717215065608065) := rfl
  have hInt19 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43244020421060063522852838769783172354208105878788257977650717215065608065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4642596313660460557609 : Int) * (8774406785539874349713359677672832950322932062264368512480960839900603488 : Int) * (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) = (40736028597104751968728374937522244477466732309459035993780352412945362312180585299820090340192 : Int) * 231957066803689436407081 * 43244020421060063522852838769783172354208105878788257977650717215065608065 := rfl
  have hBridge23 : ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH2) = N3.frac (40736028597104751968728374937522244477466732309459035993780352412945362312180585299820090340192) (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 + (40736028597104751968728374937522244477466732309459035993780352412945362312180585299820090340192 : Int) * 3) * (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) = (3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947 : Int) * 3 * 10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH2)) = N3.frac (3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947) (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947 : Int) * 10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 = (3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947 : Int) * 10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH2)) = q11EdgeS000G020082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 1 4 q11EdgeS000G020082F02LogH2 q11EdgeS000G020082F02LogH1 q11EdgeS000G020082F02LogH2_exact hBridge32
theorem q11EdgeS000G020082F02LogH0_exact : hsum (q11EdgeS000G020082F02LogY ^ 2) 0 6 = q11EdgeS000G020082F02LogH0 := by
  have hBridge1 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt2 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge6 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge8 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F02LogH0 = N3.frac (2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188) (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F02LogH1 = N3.frac (3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947) (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265) := rfl
  have hInt19 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4642596313660460557609 : Int) * (3384321406486417866872939202484614556573084426958620496401101453988251300190493303094161469242947 : Int) * (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) = (15712038085996028676577727074768113734398075963913506936948108104447282475604701517254777983816318772462890478710433723 : Int) * 231957066803689436407081 * 10030756133667939344712632482641276936286853083947484381221963304725917813634938153383024136708265 := rfl
  have hBridge23 : ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH1) = N3.frac (15712038085996028676577727074768113734398075963913506936948108104447282475604701517254777983816318772462890478710433723) (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 + (15712038085996028676577727074768113734398075963913506936948108104447282475604701517254777983816318772462890478710433723 : Int) * 1) * (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) = (2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188 : Int) * 1 * 2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH1)) = N3.frac (2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188) (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188 : Int) * 2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 = (2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188 : Int) * 2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F02LogY ^ 2) * q11EdgeS000G020082F02LogH1)) = q11EdgeS000G020082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 0 5 q11EdgeS000G020082F02LogH1 q11EdgeS000G020082F02LogH0 q11EdgeS000G020082F02LogH1_exact hBridge32
theorem q11EdgeS000G020082F02LogP0_exact : (q11EdgeS000G020082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F02LogP0 := by
  have hBridge1 : q11EdgeS000G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082F02LogP1_exact : (q11EdgeS000G020082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F02LogP1 := by
  have hBridge1 : q11EdgeS000G020082F02LogP1 = N3.frac (4642596313660460557609) (231957066803689436407081) := rfl
  have hBridge2 : q11EdgeS000G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt4 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge8 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge10 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4642596313660460557609 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 1 * 231957066803689436407081 := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogP0 * (q11EdgeS000G020082F02LogY ^ 2)) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4642596313660460557609 : Int) * 231957066803689436407081 = (4642596313660460557609 : Int) * 231957066803689436407081 := rfl
  have hBridge19 : (q11EdgeS000G020082F02LogP0 * (q11EdgeS000G020082F02LogY ^ 2)) = q11EdgeS000G020082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 0 q11EdgeS000G020082F02LogP0 q11EdgeS000G020082F02LogP1 q11EdgeS000G020082F02LogP0_exact hBridge19
theorem q11EdgeS000G020082F02LogP2_exact : (q11EdgeS000G020082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F02LogP2 := by
  have hBridge1 : q11EdgeS000G020082F02LogP2 = N3.frac (21553700531613697468711143139391191207796881) (53804080840171243934276890961023494758346940561) := rfl
  have hBridge2 : q11EdgeS000G020082F02LogP1 = N3.frac (4642596313660460557609) (231957066803689436407081) := rfl
  have hBridge3 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt4 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge8 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge10 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge9.trans hBridge8
  have hInt11 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53804080840171243934276890961023494758346940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4642596313660460557609 : Int) * (4642596313660460557609 : Int) * (53804080840171243934276890961023494758346940561 : Int) = (21553700531613697468711143139391191207796881 : Int) * 231957066803689436407081 * 231957066803689436407081 := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogP1 * (q11EdgeS000G020082F02LogY ^ 2)) = N3.frac (21553700531613697468711143139391191207796881) (53804080840171243934276890961023494758346940561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53804080840171243934276890961023494758346940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53804080840171243934276890961023494758346940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21553700531613697468711143139391191207796881 : Int) * 53804080840171243934276890961023494758346940561 = (21553700531613697468711143139391191207796881 : Int) * 53804080840171243934276890961023494758346940561 := rfl
  have hBridge19 : (q11EdgeS000G020082F02LogP1 * (q11EdgeS000G020082F02LogY ^ 2)) = q11EdgeS000G020082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 1 q11EdgeS000G020082F02LogP1 q11EdgeS000G020082F02LogP2 q11EdgeS000G020082F02LogP1_exact hBridge19
theorem q11EdgeS000G020082F02LogP3_exact : (q11EdgeS000G020082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F02LogP3 := by
  have hBridge1 : q11EdgeS000G020082F02LogP3 = N3.frac (100065130633811260880182768363719982794389937541384019213671017529) (12480236773754708087403416672376095917520376876995168247518244506512441) := rfl
  have hBridge2 : q11EdgeS000G020082F02LogP2 = N3.frac (21553700531613697468711143139391191207796881) (53804080840171243934276890961023494758346940561) := rfl
  have hBridge3 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt4 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge8 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge10 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge9.trans hBridge8
  have hInt11 : (53804080840171243934276890961023494758346940561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12480236773754708087403416672376095917520376876995168247518244506512441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21553700531613697468711143139391191207796881 : Int) * (4642596313660460557609 : Int) * (12480236773754708087403416672376095917520376876995168247518244506512441 : Int) = (100065130633811260880182768363719982794389937541384019213671017529 : Int) * 53804080840171243934276890961023494758346940561 * 231957066803689436407081 := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogP2 * (q11EdgeS000G020082F02LogY ^ 2)) = N3.frac (100065130633811260880182768363719982794389937541384019213671017529) (12480236773754708087403416672376095917520376876995168247518244506512441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12480236773754708087403416672376095917520376876995168247518244506512441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12480236773754708087403416672376095917520376876995168247518244506512441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100065130633811260880182768363719982794389937541384019213671017529 : Int) * 12480236773754708087403416672376095917520376876995168247518244506512441 = (100065130633811260880182768363719982794389937541384019213671017529 : Int) * 12480236773754708087403416672376095917520376876995168247518244506512441 := rfl
  have hBridge19 : (q11EdgeS000G020082F02LogP2 * (q11EdgeS000G020082F02LogY ^ 2)) = q11EdgeS000G020082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 2 q11EdgeS000G020082F02LogP2 q11EdgeS000G020082F02LogP3 q11EdgeS000G020082F02LogP2_exact hBridge19
theorem q11EdgeS000G020082F02LogP4_exact : (q11EdgeS000G020082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F02LogP4 := by
  have hBridge1 : q11EdgeS000G020082F02LogP4 = N3.frac (464562006606484584875842068121328314416993945475848396664071397018556500530085753328161) (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721) := rfl
  have hBridge2 : q11EdgeS000G020082F02LogP3 = N3.frac (100065130633811260880182768363719982794389937541384019213671017529) (12480236773754708087403416672376095917520376876995168247518244506512441) := rfl
  have hBridge3 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt4 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge8 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge10 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge9.trans hBridge8
  have hInt11 : (12480236773754708087403416672376095917520376876995168247518244506512441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100065130633811260880182768363719982794389937541384019213671017529 : Int) * (4642596313660460557609 : Int) * (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 : Int) = (464562006606484584875842068121328314416993945475848396664071397018556500530085753328161 : Int) * 12480236773754708087403416672376095917520376876995168247518244506512441 * 231957066803689436407081 := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogP3 * (q11EdgeS000G020082F02LogY ^ 2)) = N3.frac (464562006606484584875842068121328314416993945475848396664071397018556500530085753328161) (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464562006606484584875842068121328314416993945475848396664071397018556500530085753328161 : Int) * 2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 = (464562006606484584875842068121328314416993945475848396664071397018556500530085753328161 : Int) * 2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 := rfl
  have hBridge19 : (q11EdgeS000G020082F02LogP3 * (q11EdgeS000G020082F02LogY ^ 2)) = q11EdgeS000G020082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 3 q11EdgeS000G020082F02LogP3 q11EdgeS000G020082F02LogP4 q11EdgeS000G020082F02LogP3_exact hBridge19
theorem q11EdgeS000G020082F02LogP5_exact : (q11EdgeS000G020082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F02LogP5 := by
  have hBridge1 : q11EdgeS000G020082F02LogP5 = N3.frac (2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049) (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401) := rfl
  have hBridge2 : q11EdgeS000G020082F02LogP4 = N3.frac (464562006606484584875842068121328314416993945475848396664071397018556500530085753328161) (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721) := rfl
  have hBridge3 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt4 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge8 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge10 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge9.trans hBridge8
  have hInt11 : (2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464562006606484584875842068121328314416993945475848396664071397018556500530085753328161 : Int) * (4642596313660460557609 : Int) * (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 : Int) = (2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049 : Int) * 2894879115055682350566416300906573430385816185843429835850494460238360119375162526228866994721 * 231957066803689436407081 := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogP4 * (q11EdgeS000G020082F02LogY ^ 2)) = N3.frac (2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049) (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049 : Int) * 671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 = (2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049 : Int) * 671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 := rfl
  have hBridge19 : (q11EdgeS000G020082F02LogP4 * (q11EdgeS000G020082F02LogY ^ 2)) = q11EdgeS000G020082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 4 q11EdgeS000G020082F02LogP4 q11EdgeS000G020082F02LogP5 q11EdgeS000G020082F02LogP4_exact hBridge19
theorem q11EdgeS000G020082F02LogP6_exact : (q11EdgeS000G020082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F02LogP6 := by
  have hBridge1 : q11EdgeS000G020082F02LogP6 = N3.frac (10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841) (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481) := rfl
  have hBridge2 : q11EdgeS000G020082F02LogP5 = N3.frac (2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049) (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401) := rfl
  have hBridge3 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hInt4 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge8 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge10 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge9.trans hBridge8
  have hInt11 : (671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2156773859337971857563194698992735209519673097415104691874135142270210812274222110435519878394097041622527049 : Int) * (4642596313660460557609 : Int) * (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 : Int) = (10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841 : Int) * 671487668279576269111100105250721537393586773632263411515808057475729408019619658131004951468294506832108872434019401 * 231957066803689436407081 := rfl
  have hBridge15 : (q11EdgeS000G020082F02LogP5 * (q11EdgeS000G020082F02LogY ^ 2)) = N3.frac (10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841) (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841 : Int) * 155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 = (10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841 : Int) * 155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 := rfl
  have hBridge19 : (q11EdgeS000G020082F02LogP5 * (q11EdgeS000G020082F02LogY ^ 2)) = q11EdgeS000G020082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02LogY ^ 2) 5 q11EdgeS000G020082F02LogP5 q11EdgeS000G020082F02LogP6 q11EdgeS000G020082F02LogP5_exact hBridge19
def q11EdgeS000G020082F02LogPositive : QI := ⟨((3497411427609 : Rat) / 1099511627776), ((874352856913 : Rat) / 274877906944)⟩
theorem q11EdgeS000G020082F02LogPositive_exact : logPos q11EdgeS000G020082F02LogArgument q11EdgeS000G020082F02LogK = q11EdgeS000G020082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082F02LogArgument q11EdgeS000G020082F02LogK q11EdgeS000G020082F02LogDown q11EdgeS000G020082F02LogUp q11EdgeS000G020082F02LogY q11EdgeS000G020082F02LogH0 q11EdgeS000G020082F02LogP6 q11EdgeS000G020082F02LogPositive
    q11EdgeS000G020082F02LogDown_exact q11EdgeS000G020082F02LogUp_exact q11EdgeS000G020082F02LogY_exact q11EdgeS000G020082F02LogH0_exact q11EdgeS000G020082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F02LogDown = N3.frac (206741306547) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082F02LogUp = N3.frac (826965226189) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082F02LogY = N3.frac (-68136600397) (481619213491) := rfl
  have hBridge7 : q11EdgeS000G020082F02LogH0 = N3.frac (2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188) (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465) := rfl
  have hBridge8 : q11EdgeS000G020082F02LogP6 = N3.frac (10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841) (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206741306547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206741306546 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481619213491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481619213490 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68136600397 : Int) * 1 < (0 : Int) * 481619213491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68136600396 rfl
  have hBridge16 : q11EdgeS000G020082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082F02LogY) = N3.frac (68136600397) (481619213491) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68136600397) (481619213491))
  have hInt18 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68136600397 : Int) * (2342416808674727801146539591768518240803176246599706227839223027257849681263586816941186934821456784945720133462587658188 : Int) * (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 : Int) = (-159604318055885931339468246603671037898411440242926513263873376171228742413750832972838844028806885497250898069137843215539781100636 : Int) * 481619213491 * 2326704770588731772469961864693750127068778170635792720902274919153402398787982115423932156837640466173257242983877224465 := rfl
  have hBridge22 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0) = N3.frac (-159604318055885931339468246603671037898411440242926513263873376171228742413750832972838844028806885497250898069137843215539781100636) (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-159604318055885931339468246603671037898411440242926513263873376171228742413750832972838844028806885497250898069137843215539781100636 : Int) * (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 : Int) = (-319208636111771862678936493207342075796822880485853026527746752342457484827501665945677688057613770994501796138275686431079562201272 : Int) * 1 * 1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) = N3.frac (-319208636111771862678936493207342075796822880485853026527746752342457484827501665945677688057613770994501796138275686431079562201272) (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75015231484255456469018411846280050387332066196702418780879558157338498352654287811701654377885864518826635518230539201456233878602289803465233454687171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68136600397 : Int) * (10013030368761712832595520698678154392353491630144105611978037092901714594105444694075636968145603523124920818994241833878225265841 : Int) * (75015231484255456469018411846280050387332066196702418780879558157338498352654287811701654377885864518826635518230539201456233878602289803465233454687171 : Int) = (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877 : Int) * 481619213491 * 155756309928979324780154821978051014331334448154619622155649599632800664314339057801170355297912959439081539368823941355852177502060887778481 := rfl
  have hBridge32 : ((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) = N3.frac (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877) (75015231484255456469018411846280050387332066196702418780879558157338498352654287811701654377885864518826635518230539201456233878602289803465233454687171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481619213491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68136600397 : Int) * (-68136600397 : Int) * (231957066803689436407081 : Int) = (4642596313660460557609 : Int) * 481619213491 * 481619213491 := rfl
  have hBridge37 : (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) = N3.frac (4642596313660460557609) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082F02LogY ^ 2) = (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogY) := pow_two q11EdgeS000G020082F02LogY
  have hBridge39 : (q11EdgeS000G020082F02LogY ^ 2) = N3.frac (4642596313660460557609) (231957066803689436407081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231957066803689436407081 - (4642596313660460557609 : Int) * 1) * (231957066803689436407081 : Int) = (227314470490028975849472 : Int) * 1 * 231957066803689436407081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2)) = N3.frac (227314470490028975849472) (231957066803689436407081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (75015231484255456469018411846280050387332066196702418780879558157338498352654287811701654377885864518826635518230539201456233878602289803465233454687171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231957066803689436407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73513809510110838166427184794163439980154889357760874968909074520515911132711075151315358775282967039482022908419757464171045354664609794638696574615552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227314470490028975849472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877 : Int) * 231957066803689436407081 * (73513809510110838166427184794163439980154889357760874968909074520515911132711075151315358775282967039482022908419757464171045354664609794638696574615552 : Int) = (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877 : Int) * 75015231484255456469018411846280050387332066196702418780879558157338498352654287811701654377885864518826635518230539201456233878602289803465233454687171 * (227314470490028975849472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))) = N3.frac (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877) (73513809510110838166427184794163439980154889357760874968909074520515911132711075151315358775282967039482022908419757464171045354664609794638696574615552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73513809510110838166427184794163439980154889357760874968909074520515911132711075151315358775282967039482022908419757464171045354664609794638696574615552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877 : Int) * (36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 : Int) = (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877 : Int) * 1 * 73513809510110838166427184794163439980154889357760874968909074520515911132711075151315358775282967039482022908419757464171045354664609794638696574615552 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2)))) = N3.frac (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877) (36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G020082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G020082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G020082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826965226189 : Int) * 274877906944 - (206741306547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G020082F02LogUp - q11EdgeS000G020082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826965226188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206741306547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (826965226188 : Int) = (1 : Int) * 1099511627776 * (206741306547 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082F02LogUp - q11EdgeS000G020082F02LogDown) / q11EdgeS000G020082F02LogDown) = N3.frac (1) (826965226188) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1572378703410704038559692563652940244019979577929885381279444093911034765894097996292022951582441239455587712207867034650325136752548598385327676734832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-319208636111771862678936493207342075796822880485853026527746752342457484827501665945677688057613770994501796138275686431079562201272 : Int) * 36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 - (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877 : Int) * 1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315) * (1572378703410704038559692563652940244019979577929885381279444093911034765894097996292022951582441239455587712207867034650325136752548598385327676734832640 : Int) = (-447905815421727048984561861981544958970850818916125856058921075415251114735151924719122351439638865347225319039599339079631332514530183235977221510070037 : Int) * 1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 * 36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) = N3.frac (-447905815421727048984561861981544958970850818916125856058921075415251114735151924719122351439638865347225319039599339079631332514530183235977221510070037) (1572378703410704038559692563652940244019979577929885381279444093911034765894097996292022951582441239455587712207867034650325136752548598385327676734832640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1572378703410704038559692563652940244019979577929885381279444093911034765894097996292022951582441239455587712207867034650325136752548598385327676734832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29990743702138977786249018929537587051772681768987376809681779745312400167352638173904856712006401814567331546933499043470862135935756652552178892800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-447905815421727048984561861981544958970850818916125856058921075415251114735151924719122351439638865347225319039599339079631332514530183235977221510070037 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1572378703410704038559692563652940244019979577929885381279444093911034765894097996292022951582441239455587712207867034650325136752548598385327676734832640) * (29990743702138977786249018929537587051772681768987376809681779745312400167352638173904856712006401814567331546933499043470862135935756652552178892800000000000000000000 : Int) = (95396871753433852762923978411466177810271276193241507266927526925173000185126436947713523510415498722800823570517996903298010164175791858206334275139695866601449476863 : Int) * 1572378703410704038559692563652940244019979577929885381279444093911034765894097996292022951582441239455587712207867034650325136752548598385327676734832640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) + ((q11EdgeS000G020082F02LogK : Rat) * L2.lo)) = N3.frac (95396871753433852762923978411466177810271276193241507266927526925173000185126436947713523510415498722800823570517996903298010164175791858206334275139695866601449476863) (29990743702138977786249018929537587051772681768987376809681779745312400167352638173904856712006401814567331546933499043470862135935756652552178892800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-319208636111771862678936493207342075796822880485853026527746752342457484827501665945677688057613770994501796138275686431079562201272 : Int) * 36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 + (682253848999342378987827950177975651945260211570813043608312650139487692494705736802215589391777605367558078556076623278941091698157311138877 : Int) * 1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315) * (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 : Int) = (-4031152338270207977131563126013277109100616118247282341620763635158859292008961799251177745619043784293359115223374331228502992705987008516213864013695043 : Int) * 1120585721636702585284145399696567697782146251803960281654256522435317274880900678093448585414687659102598743903514026840541363257315 * 36756904755055419083213592397081719990077444678880437484454537260257955566355537575657679387641483519741011454209878732085522677332304897319348287307776 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) = N3.frac (-4031152338270207977131563126013277109100616118247282341620763635158859292008961799251177745619043784293359115223374331228502992705987008516213864013695043) (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826965226188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4031152338270207977131563126013277109100616118247282341620763635158859292008961799251177745619043784293359115223374331228502992705987008516213864013695043 : Int) * 826965226188 + (1 : Int) * 14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760) * (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 : Int) = (-4031152338253095518369628202645902690046373961499106946476987669246013138966990677576520640881495036537933173556172701668765136262405172561990134386067523 : Int) * 14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 * 826965226188 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) + ((q11EdgeS000G020082F02LogUp - q11EdgeS000G020082F02LogDown) / q11EdgeS000G020082F02LogDown)) = N3.frac (-4031152338253095518369628202645902690046373961499106946476987669246013138966990677576520640881495036537933173556172701668765136262405172561990134386067523) (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (269916693319250800076241170365838283465954135920886391287136017707811601506173743565143710408057616331105983922401491391237759223421809872969610035200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4031152338253095518369628202645902690046373961499106946476987669246013138966990677576520640881495036537933173556172701668765136262405172561990134386067523 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760) * (269916693319250800076241170365838283465954135920886391287136017707811601506173743565143710408057616331105983922401491391237759223421809872969610035200000000000000000000 : Int) = (858571845791251047901025461404670431347633852799079725166336257999204320235453873941805307757307778479806024550384460644075293370772901510254360510986791167930725373193 : Int) * 14151408330696336347037233072876462196179816201368968431514996845199312893046881966628206564241971155100289409870803311852926230772937385467949090613493760 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) + ((q11EdgeS000G020082F02LogUp - q11EdgeS000G020082F02LogDown) / q11EdgeS000G020082F02LogDown)) + ((q11EdgeS000G020082F02LogK : Rat) * L2.hi)) = N3.frac (858571845791251047901025461404670431347633852799079725166336257999204320235453873941805307757307778479806024550384460644075293370772901510254360510986791167930725373193) (269916693319250800076241170365838283465954135920886391287136017707811601506173743565143710408057616331105983922401491391237759223421809872969610035200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29990743702138977786249018929537587051772681768987376809681779745312400167352638173904856712006401814567331546933499043470862135935756652552178892800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497411427609 : Int) * 29990743702138977786249018929537587051772681768987376809681779745312400167352638173904856712006401814567331546933499043470862135935756652552178892800000000000000000000 ≤ (95396871753433852762923978411466177810271276193241507266927526925173000185126436947713523510415498722800823570517996903298010164175791858206334275139695866601449476863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2862602576538781003342557975013839547257314698044867670091688962837242822509512988495149772363411639319822837058525197620212118079407701623080765338667346660780146688 rfl
  have hInt115 : (95396871753433852762923978411466177810271276193241507266927526925173000185126436947713523510415498722800823570517996903298010164175791858206334275139695866601449476863 : Int) * 1099511627776 < ((3497411427609 : Int)+1) * 29990743702138977786249018929537587051772681768987376809681779745312400167352638173904856712006401814567331546933499043470862135935756652552178892800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27128141125600196782906460954523747504515367070942509139590090782475157344843125185409706939642990175247508709874973845850650017856348950929098127461332653339219853311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) + ((q11EdgeS000G020082F02LogK : Rat) * L2.lo))) = N3.frac (3497411427609) 1099511627776 := root129_rdn_cert (3497411427609 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (269916693319250800076241170365838283465954135920886391287136017707811601506173743565143710408057616331105983922401491391237759223421809872969610035200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497411427652 : Int)-1) * 269916693319250800076241170365838283465954135920886391287136017707811601506173743565143710408057616331105983922401491391237759223421809872969610035200000000000000000000 < (858571845791251047901025461404670431347633852799079725166336257999204320235453873941805307757307778479806024550384460644075293370772901510254360510986791167930725373193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65219760751641913701064483799071853203147151517304228373653256247650151299024689086019769320552848289384042342597506837389697577369893091453525771292024683860504608767 rfl
  have hInt119 : (858571845791251047901025461404670431347633852799079725166336257999204320235453873941805307757307778479806024550384460644075293370772901510254360510986791167930725373193 : Int) * 1099511627776 ≤ (3497411427652 : Int) * 269916693319250800076241170365838283465954135920886391287136017707811601506173743565143710408057616331105983922401491391237759223421809872969610035200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204696932567608886375176686566766430262806984403582162913482761460161450207149054479123941087504768041721941579803984553848061646051916781516084263907975316139495391232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) + ((q11EdgeS000G020082F02LogUp - q11EdgeS000G020082F02LogDown) / q11EdgeS000G020082F02LogDown)) + ((q11EdgeS000G020082F02LogK : Rat) * L2.hi))) = N3.frac (3497411427652) 1099511627776 := root129_rup_cert (3497411427652 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082F02LogPositive.lo = N3.frac (3497411427609) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G020082F02LogPositive.hi = N3.frac (874352856913) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497411427609 : Int) * 1099511627776 = (3497411427609 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) + ((q11EdgeS000G020082F02LogK : Rat) * L2.lo))) = q11EdgeS000G020082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497411427652 : Int) * 274877906944 = (874352856913 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082F02LogY * q11EdgeS000G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F02LogY) * q11EdgeS000G020082F02LogP6) / ((1 : Rat) - (q11EdgeS000G020082F02LogY ^ 2))))) + ((q11EdgeS000G020082F02LogUp - q11EdgeS000G020082F02LogDown) / q11EdgeS000G020082F02LogDown)) + ((q11EdgeS000G020082F02LogK : Rat) * L2.hi))) = q11EdgeS000G020082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082F02LogValue : QI := ⟨((3497411427609 : Rat) / 1099511627776), ((874352856913 : Rat) / 274877906944)⟩
theorem q11EdgeS000G020082F02LogValue_exact : logI q11EdgeS000G020082F02LogArgument = q11EdgeS000G020082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082F02LogArgument q11EdgeS000G020082F02LogK q11EdgeS000G020082F02LogPositive q11EdgeS000G020082F02LogValue q11EdgeS000G020082F02LogK_exact q11EdgeS000G020082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F02LogArgument = N3.frac (601993984729039018848478085181774311404500601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (601993984729039018848478085181774311404500601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601993984729039018848478085181774311404500600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F02LogPositive.lo = N3.frac (3497411427609) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082F02LogPositive.hi = N3.frac (874352856913) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G020082F02LogValue.lo = N3.frac (3497411427609) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082F02LogValue.hi = N3.frac (874352856913) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497411427609 : Int) * 1099511627776 = (3497411427609 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082F02LogPositive.lo = q11EdgeS000G020082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874352856913 : Int) * 274877906944 = (874352856913 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G020082F02LogPositive.hi = q11EdgeS000G020082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082F02AtanMagnitude : Rat := ((24534905093148088200949 : Rat) / 180046658550000000000)
def q11EdgeS000G020082F02AtanReduced : Rat := ((180046658550000000000 : Rat) / 24534905093148088200949)
def q11EdgeS000G020082F02AtanRatio : Rat := ((180046658550000000000 : Rat) / 24534905093148088200949)
def q11EdgeS000G020082F02AtanDown : Rat := ((4034321589 : Rat) / 549755813888)
def q11EdgeS000G020082F02AtanUp : Rat := ((8068643179 : Rat) / 1099511627776)
def q11EdgeS000G020082F02AtanIndex : Nat := 0
theorem q11EdgeS000G020082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082F02AtanArgument = q11EdgeS000G020082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082F02AtanArgument = N3.frac (24534905093148088200949) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (24534905093148088200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24534905093148088200949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082F02AtanMagnitude = N3.frac (24534905093148088200949) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24534905093148088200949 : Int) * 180046658550000000000 = (24534905093148088200949 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082F02AtanArgument = q11EdgeS000G020082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082F02AtanMagnitude = q11EdgeS000G020082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G020082F02AtanMagnitude = N3.frac (24534905093148088200949) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (24534905093148088200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24354858434598088200948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (24534905093148088200949 : Int) = (180046658550000000000 : Int) * 1 * (24534905093148088200949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082F02AtanMagnitude) = N3.frac (180046658550000000000) (24534905093148088200949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082F02AtanReduced = N3.frac (180046658550000000000) (24534905093148088200949) := rfl
  have hInt14 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 24534905093148088200949 = (180046658550000000000 : Int) * 24534905093148088200949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082F02AtanMagnitude) = q11EdgeS000G020082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082F02AtanIndex_exact : atIdx q11EdgeS000G020082F02AtanReduced = q11EdgeS000G020082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G020082F02AtanReduced = N3.frac (180046658550000000000) (24534905093148088200949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24534905093148088200949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24534905093148088200948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 24534905093148088200949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23094531824748088200948 rfl
  have hBridge13 : q11EdgeS000G020082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082F02AtanIndex]
theorem q11EdgeS000G020082F02AtanRatio_exact : (q11EdgeS000G020082F02AtanReduced - (q11EdgeS000G020082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082F02AtanReduced * ((q11EdgeS000G020082F02AtanIndex : Rat) / 4)) = q11EdgeS000G020082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G020082F02AtanReduced = N3.frac (180046658550000000000) (24534905093148088200949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 24534905093148088200949) * (24534905093148088200949 : Int) = (180046658550000000000 : Int) * 24534905093148088200949 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082F02AtanReduced - ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (24534905093148088200949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24534905093148088200949 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082F02AtanReduced * ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082F02AtanReduced * ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (24534905093148088200949 : Int) = (180046658550000000000 : Int) * 24534905093148088200949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F02AtanReduced - ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F02AtanReduced * ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (24534905093148088200949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082F02AtanRatio = N3.frac (180046658550000000000) (24534905093148088200949) := rfl
  have hInt35 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24534905093148088200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 24534905093148088200949 = (180046658550000000000 : Int) * 24534905093148088200949 := rfl
  have hBridge38 : ((q11EdgeS000G020082F02AtanReduced - ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F02AtanReduced * ((q11EdgeS000G020082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082F02AtanDown_exact : rdn q11EdgeS000G020082F02AtanRatio = q11EdgeS000G020082F02AtanDown := by
  have hBridge1 : q11EdgeS000G020082F02AtanRatio = N3.frac (180046658550000000000) (24534905093148088200949) := rfl
  have hInt2 : 0 < (24534905093148088200949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8068643178 : Int) * 24534905093148088200949 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15233391478470558024078 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((8068643178 : Int)+1) * 24534905093148088200949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9301513614677530176870 rfl
  have hBridge5 : (rdn q11EdgeS000G020082F02AtanRatio) = N3.frac (8068643178) 1099511627776 := root129_rdn_cert (8068643178 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8068643178 : Int) * 549755813888 = (4034321589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082F02AtanRatio) = q11EdgeS000G020082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082F02AtanUp_exact : rup q11EdgeS000G020082F02AtanRatio = q11EdgeS000G020082F02AtanUp := by
  have hBridge1 : q11EdgeS000G020082F02AtanRatio = N3.frac (180046658550000000000) (24534905093148088200949) := rfl
  have hInt2 : 0 < (24534905093148088200949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8068643179 : Int)-1) * 24534905093148088200949 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15233391478470558024077 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (8068643179 : Int) * 24534905093148088200949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9301513614677530176871 rfl
  have hBridge5 : (rup q11EdgeS000G020082F02AtanRatio) = N3.frac (8068643179) 1099511627776 := root129_rup_cert (8068643179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F02AtanUp = N3.frac (8068643179) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8068643179 : Int) * 1099511627776 = (8068643179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082F02AtanRatio) = q11EdgeS000G020082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082F02AtanH0 : Rat := ((970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G020082F02AtanH1 : Rat := ((3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G020082F02AtanH2 : Rat := ((2125656110298992652389270926844076306148131970915526315961724926062647013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G020082F02AtanH3 : Rat := ((1004740292366710507530555298494045357079638561111 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G020082F02AtanH4 : Rat := ((3324399522184078987077695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G020082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F02AtanP1 : Rat := ((16275750683471484921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G020082F02AtanP2 : Rat := ((264900060310522508539202200116730376241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G020082F02AtanP3 : Rat := ((4311447337650624294452195481232304675556365534823288161961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G020082F02AtanP4 : Rat := ((70172041952518462383194578635586670629595979911000416221575841137365417290081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G020082F02AtanP5 : Rat := ((1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G020082F02AtanP6 : Rat := ((18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G020082F02AtanH6_exact : hsum (-q11EdgeS000G020082F02AtanDown ^ 2) 6 0 = q11EdgeS000G020082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge8 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (-16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082F02AtanH5_exact : hsum (-q11EdgeS000G020082F02AtanDown ^ 2) 5 1 = q11EdgeS000G020082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge8 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (-16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16275750683471484921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH6)) = q11EdgeS000G020082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F02AtanDown ^ 2) 5 0 q11EdgeS000G020082F02AtanH6 q11EdgeS000G020082F02AtanH5 q11EdgeS000G020082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce877383a78a8d0a : q11EdgeS000G020082F02AtanH4 = N3.frac (3324399522184078987077695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanH4_exact : hsum (-q11EdgeS000G020082F02AtanDown ^ 2) 4 2 = q11EdgeS000G020082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge8 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (-16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F02AtanH4 = N3.frac (3324399522184078987077695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce877383a78a8d0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16275750683471484921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-16275750683471484921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH5) = N3.frac (-16275750683471484921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-16275750683471484921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324399522184078987077695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH5)) = N3.frac (3324399522184078987077695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324399522184078987077695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324399522184078987077695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH5)) = q11EdgeS000G020082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F02AtanDown ^ 2) 4 1 q11EdgeS000G020082F02AtanH5 q11EdgeS000G020082F02AtanH4 q11EdgeS000G020082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_01f7d99ae71f8617 : q11EdgeS000G020082F02AtanH3 = N3.frac (1004740292366710507530555298494045357079638561111) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanH3_exact : hsum (-q11EdgeS000G020082F02AtanDown ^ 2) 3 3 = q11EdgeS000G020082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge8 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (-16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F02AtanH3 = N3.frac (1004740292366710507530555298494045357079638561111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01f7d99ae71f8617
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F02AtanH4 = N3.frac (3324399522184078987077695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce877383a78a8d0a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16275750683471484921 : Int) * (3324399522184078987077695 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-6011899755035533496860571199888419116437455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH4) = N3.frac (-6011899755035533496860571199888419116437455) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-6011899755035533496860571199888419116437455 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004740292366710507530555298494045357079638561111 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH4)) = N3.frac (1004740292366710507530555298494045357079638561111) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004740292366710507530555298494045357079638561111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004740292366710507530555298494045357079638561111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH4)) = q11EdgeS000G020082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F02AtanDown ^ 2) 3 2 q11EdgeS000G020082F02AtanH4 q11EdgeS000G020082F02AtanH3 q11EdgeS000G020082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57eec9f4f3d129df : q11EdgeS000G020082F02AtanH2 = N3.frac (2125656110298992652389270926844076306148131970915526315961724926062647013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanH2_exact : hsum (-q11EdgeS000G020082F02AtanDown ^ 2) 2 4 = q11EdgeS000G020082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge8 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (-16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F02AtanH2 = N3.frac (2125656110298992652389270926844076306148131970915526315961724926062647013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_57eec9f4f3d129df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F02AtanH3 = N3.frac (1004740292366710507530555298494045357079638561111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01f7d99ae71f8617
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-16275750683471484921 : Int) * (1004740292366710507530555298494045357079638561111 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-16352902500198828126775747449506641361918502590548605666506973507231 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH3) = N3.frac (-16352902500198828126775747449506641361918502590548605666506973507231) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-16352902500198828126775747449506641361918502590548605666506973507231 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125656110298992652389270926844076306148131970915526315961724926062647013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH3)) = N3.frac (2125656110298992652389270926844076306148131970915526315961724926062647013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125656110298992652389270926844076306148131970915526315961724926062647013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125656110298992652389270926844076306148131970915526315961724926062647013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH3)) = q11EdgeS000G020082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F02AtanDown ^ 2) 2 3 q11EdgeS000G020082F02AtanH3 q11EdgeS000G020082F02AtanH2 q11EdgeS000G020082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31ef59f12d963d9d : q11EdgeS000G020082F02AtanH1 = N3.frac (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanH1_exact : hsum (-q11EdgeS000G020082F02AtanDown ^ 2) 1 5 = q11EdgeS000G020082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge8 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (-16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F02AtanH1 = N3.frac (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31ef59f12d963d9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F02AtanH2 = N3.frac (2125656110298992652389270926844076306148131970915526315961724926062647013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_57eec9f4f3d129df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16275750683471484921 : Int) * (2125656110298992652389270926844076306148131970915526315961724926062647013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-34596648890024167799574145706545853838485252121324737388923199489976886538411037846975190973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH2) = N3.frac (-34596648890024167799574145706545853838485252121324737388923199489976886538411037846975190973) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-34596648890024167799574145706545853838485252121324737388923199489976886538411037846975190973 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH2)) = N3.frac (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH2)) = q11EdgeS000G020082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F02AtanDown ^ 2) 1 4 q11EdgeS000G020082F02AtanH2 q11EdgeS000G020082F02AtanH1 q11EdgeS000G020082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bda16f82bf4eddea : q11EdgeS000G020082F02AtanH0 = N3.frac (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanH0_exact : hsum (-q11EdgeS000G020082F02AtanDown ^ 2) 0 6 = q11EdgeS000G020082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge8 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (-16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F02AtanH0 = N3.frac (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bda16f82bf4eddea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F02AtanH1 = N3.frac (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31ef59f12d963d9d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16275750683471484921 : Int) * (3212220463293761106098489390356933347290208142319070855591001273415415203815176219069429400484041 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-17427099800304840754530655505090610143125286084203722677288499074528846463310201663612540149199146483584099477548587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH1) = N3.frac (-17427099800304840754530655505090610143125286084203722677288499074528846463310201663612540149199146483584099477548587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-17427099800304840754530655505090610143125286084203722677288499074528846463310201663612540149199146483584099477548587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH1)) = N3.frac (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F02AtanDown ^ 2)) * q11EdgeS000G020082F02AtanH1)) = q11EdgeS000G020082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F02AtanDown ^ 2) 0 5 q11EdgeS000G020082F02AtanH1 q11EdgeS000G020082F02AtanH0 q11EdgeS000G020082F02AtanH1_exact hBridge33
theorem q11EdgeS000G020082F02AtanP0_exact : (q11EdgeS000G020082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d34c20f7fccb60f0 : q11EdgeS000G020082F02AtanP1 = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanP1_exact : (q11EdgeS000G020082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G020082F02AtanP1 = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d34c20f7fccb60f0
  have hBridge2 : q11EdgeS000G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge10 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16275750683471484921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02AtanP0 * (q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16275750683471484921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (16275750683471484921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F02AtanP0 * (q11EdgeS000G020082F02AtanDown ^ 2)) = q11EdgeS000G020082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02AtanDown ^ 2) 0 q11EdgeS000G020082F02AtanP0 q11EdgeS000G020082F02AtanP1 q11EdgeS000G020082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fc78b4856bcc88cd : q11EdgeS000G020082F02AtanP2 = N3.frac (264900060310522508539202200116730376241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanP2_exact : (q11EdgeS000G020082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G020082F02AtanP2 = N3.frac (264900060310522508539202200116730376241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc78b4856bcc88cd
  have hBridge2 : q11EdgeS000G020082F02AtanP1 = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d34c20f7fccb60f0
  have hBridge3 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge10 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16275750683471484921 : Int) * (16275750683471484921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (264900060310522508539202200116730376241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02AtanP1 * (q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (264900060310522508539202200116730376241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264900060310522508539202200116730376241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (264900060310522508539202200116730376241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F02AtanP1 * (q11EdgeS000G020082F02AtanDown ^ 2)) = q11EdgeS000G020082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02AtanDown ^ 2) 1 q11EdgeS000G020082F02AtanP1 q11EdgeS000G020082F02AtanP2 q11EdgeS000G020082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2adf13309a6741cf : q11EdgeS000G020082F02AtanP3 = N3.frac (4311447337650624294452195481232304675556365534823288161961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanP3_exact : (q11EdgeS000G020082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G020082F02AtanP3 = N3.frac (4311447337650624294452195481232304675556365534823288161961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2adf13309a6741cf
  have hBridge2 : q11EdgeS000G020082F02AtanP2 = N3.frac (264900060310522508539202200116730376241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc78b4856bcc88cd
  have hBridge3 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge10 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264900060310522508539202200116730376241 : Int) * (16275750683471484921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4311447337650624294452195481232304675556365534823288161961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02AtanP2 * (q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (4311447337650624294452195481232304675556365534823288161961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4311447337650624294452195481232304675556365534823288161961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4311447337650624294452195481232304675556365534823288161961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F02AtanP2 * (q11EdgeS000G020082F02AtanDown ^ 2)) = q11EdgeS000G020082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02AtanDown ^ 2) 2 q11EdgeS000G020082F02AtanP2 q11EdgeS000G020082F02AtanP3 q11EdgeS000G020082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10b6d0d60d5ebb75 : q11EdgeS000G020082F02AtanP4 = N3.frac (70172041952518462383194578635586670629595979911000416221575841137365417290081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanP4_exact : (q11EdgeS000G020082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G020082F02AtanP4 = N3.frac (70172041952518462383194578635586670629595979911000416221575841137365417290081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_10b6d0d60d5ebb75
  have hBridge2 : q11EdgeS000G020082F02AtanP3 = N3.frac (4311447337650624294452195481232304675556365534823288161961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2adf13309a6741cf
  have hBridge3 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge10 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4311447337650624294452195481232304675556365534823288161961 : Int) * (16275750683471484921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (70172041952518462383194578635586670629595979911000416221575841137365417290081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02AtanP3 * (q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (70172041952518462383194578635586670629595979911000416221575841137365417290081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70172041952518462383194578635586670629595979911000416221575841137365417290081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (70172041952518462383194578635586670629595979911000416221575841137365417290081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F02AtanP3 * (q11EdgeS000G020082F02AtanDown ^ 2)) = q11EdgeS000G020082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02AtanDown ^ 2) 3 q11EdgeS000G020082F02AtanP3 q11EdgeS000G020082F02AtanP4 q11EdgeS000G020082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2084b07520aeb318 : q11EdgeS000G020082F02AtanP5 = N3.frac (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanP5_exact : (q11EdgeS000G020082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G020082F02AtanP5 = N3.frac (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2084b07520aeb318
  have hBridge2 : q11EdgeS000G020082F02AtanP4 = N3.frac (70172041952518462383194578635586670629595979911000416221575841137365417290081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_10b6d0d60d5ebb75
  have hBridge3 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge10 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70172041952518462383194578635586670629595979911000416221575841137365417290081 : Int) * (16275750683471484921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02AtanP4 * (q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F02AtanP4 * (q11EdgeS000G020082F02AtanDown ^ 2)) = q11EdgeS000G020082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02AtanDown ^ 2) 4 q11EdgeS000G020082F02AtanP4 q11EdgeS000G020082F02AtanP5 q11EdgeS000G020082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0504b80dd1f465b : q11EdgeS000G020082F02AtanP6 = N3.frac (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanP6_exact : (q11EdgeS000G020082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G020082F02AtanP6 = N3.frac (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e0504b80dd1f465b
  have hBridge2 : q11EdgeS000G020082F02AtanP5 = N3.frac (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2084b07520aeb318
  have hBridge3 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4034321589 : Int) * (4034321589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16275750683471484921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F02AtanDown ^ 2) = (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanDown) := pow_two q11EdgeS000G020082F02AtanDown
  have hBridge10 : (q11EdgeS000G020082F02AtanDown ^ 2) = N3.frac (16275750683471484921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1142102659769292077359780823937828930240970679240967384381852894000971491233775128794468874368601 : Int) * (16275750683471484921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F02AtanP5 * (q11EdgeS000G020082F02AtanDown ^ 2)) = N3.frac (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F02AtanP5 * (q11EdgeS000G020082F02AtanDown ^ 2)) = q11EdgeS000G020082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F02AtanDown ^ 2) 5 q11EdgeS000G020082F02AtanP5 q11EdgeS000G020082F02AtanP6 q11EdgeS000G020082F02AtanP5_exact hBridge19
def q11EdgeS000G020082F02AtanSeries : QI := ⟨((15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Rat) / (5005 * 2 ^ 507)), ((15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G020082F02AtanShifted : QI := ⟨((15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Rat) / (5005 * 2 ^ 507)), ((15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G020082F02AtanPositive : QI := ⟨((62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G020082F02AtanValue : QI := ⟨((214880040979 : Rat) / 137438953472), ((859520163917 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9fe6a4dd6c1dbfdd : q11EdgeS000G020082F02AtanSeries.lo = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e6f7e5336ad8714 : q11EdgeS000G020082F02AtanSeries.hi = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanSeries_exact : atser q11EdgeS000G020082F02AtanRatio = q11EdgeS000G020082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082F02AtanRatio q11EdgeS000G020082F02AtanDown q11EdgeS000G020082F02AtanUp q11EdgeS000G020082F02AtanH0 q11EdgeS000G020082F02AtanP6 q11EdgeS000G020082F02AtanSeries
    q11EdgeS000G020082F02AtanDown_exact q11EdgeS000G020082F02AtanUp_exact q11EdgeS000G020082F02AtanH0_exact q11EdgeS000G020082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F02AtanDown = N3.frac (4034321589) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082F02AtanUp = N3.frac (8068643179) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082F02AtanH0 = N3.frac (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bda16f82bf4eddea
  have hBridge7 : q11EdgeS000G020082F02AtanP6 = N3.frac (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e0504b80dd1f465b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4034321589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4034321589 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4034321589 : Int) * (970848005579359662949801017412033553547021650338184402175568660981540055603227959263583907980215122242991729581682397653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (3916713068546403141034145667799531873467136970609746484759955217349648976788362974145489101477571252529175638599831235792780830617 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanH0) = N3.frac (3916713068546403141034145667799531873467136970609746484759955217349648976788362974145489101477571252529175638599831235792780830617) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4034321589 : Int) * (18588578145334656332830156135256324111258280069325327399598909619530692896673313482612598407758423901973121767365521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (74992302120537183673432268366705392410830517238687584992695111018932450401178094863068781879806834644343784843808557024532869 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanP6) = N3.frac (74992302120537183673432268366705392410830517238687584992695111018932450401178094863068781879806834644343784843808557024532869) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74992302120537183673432268366705392410830517238687584992695111018932450401178094863068781879806834644343784843808557024532869 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (74992302120537183673432268366705392410830517238687584992695111018932450401178094863068781879806834644343784843808557024532869 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanP6) / (13 : Rat)) = N3.frac (74992302120537183673432268366705392410830517238687584992695111018932450401178094863068781879806834644343784843808557024532869) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3916713068546403141034145667799531873467136970609746484759955217349648976788362974145489101477571252529175638599831235792780830617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (74992302120537183673432268366705392410830517238687584992695111018932450401178094863068781879806834644343784843808557024532869 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanH0) - ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanP6) / (13 : Rat))) = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3916713068546403141034145667799531873467136970609746484759955217349648976788362974145489101477571252529175638599831235792780830617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (74992302120537183673432268366705392410830517238687584992695111018932450401178094863068781879806834644343784843808557024532869 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (15388800558910316452396452679904655596621629195814303772383519632480278573130434146220547139248975033552619141349043710260117553346536670436225557094473989 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanH0) + ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanP6) / (13 : Rat))) = N3.frac (15388800558910316452396452679904655596621629195814303772383519632480278573130434146220547139248975033552619141349043710260117553346536670436225557094473989) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8068643179 : Int) * 549755813888 - (4034321589 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G020082F02AtanUp - q11EdgeS000G020082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((15388800558910316452396452679904655596621629195814303772383519632480278573130434146220547139248975033552619141349043710260117553346536670436225557094473989 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanH0) + ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F02AtanUp - q11EdgeS000G020082F02AtanDown)) = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082F02AtanSeries.lo = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fe6a4dd6c1dbfdd
  have hBridge52 : q11EdgeS000G020082F02AtanSeries.hi = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e6f7e5336ad8714
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanH0) - ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanP6) / (13 : Rat))) = q11EdgeS000G020082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanH0) + ((q11EdgeS000G020082F02AtanDown * q11EdgeS000G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F02AtanUp - q11EdgeS000G020082F02AtanDown)) = q11EdgeS000G020082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7af4490a5bed1917 : q11EdgeS000G020082F02AtanShifted.lo = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09ed3ab20b417a6e : q11EdgeS000G020082F02AtanShifted.hi = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanShifted_exact : atanS q11EdgeS000G020082F02AtanReduced = q11EdgeS000G020082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082F02AtanReduced q11EdgeS000G020082F02AtanRatio q11EdgeS000G020082F02AtanIndex q11EdgeS000G020082F02AtanSeries q11EdgeS000G020082F02AtanShifted
    q11EdgeS000G020082F02AtanIndex_exact q11EdgeS000G020082F02AtanRatio_exact q11EdgeS000G020082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F02AtanSeries.lo = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fe6a4dd6c1dbfdd
  have hBridge5 : q11EdgeS000G020082F02AtanSeries.hi = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e6f7e5336ad8714
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082F02AtanSeries.lo) = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082F02AtanSeries.hi) = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082F02AtanShifted.lo = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7af4490a5bed1917
  have hBridge17 : q11EdgeS000G020082F02AtanShifted.hi = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09ed3ab20b417a6e
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082F02AtanSeries.lo) = q11EdgeS000G020082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082F02AtanSeries.hi) = q11EdgeS000G020082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c8e8cd67dcaaebb6 : q11EdgeS000G020082F02AtanPositive.lo = N3.frac (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a93d44e610eca6d2 : q11EdgeS000G020082F02AtanPositive.hi = N3.frac (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F02AtanPositive_exact : atanP q11EdgeS000G020082F02AtanMagnitude = q11EdgeS000G020082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082F02AtanMagnitude q11EdgeS000G020082F02AtanReduced q11EdgeS000G020082F02AtanShifted q11EdgeS000G020082F02AtanPositive
    q11EdgeS000G020082F02AtanReduced_exact q11EdgeS000G020082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F02AtanMagnitude = N3.frac (24534905093148088200949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (24534905093148088200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24354858434598088200948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082F02AtanShifted.lo = N3.frac (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7af4490a5bed1917
  have hBridge24 : q11EdgeS000G020082F02AtanShifted.hi = N3.frac (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09ed3ab20b417a6e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (15388800560817585921919345882793436618974509732956849390552242851480532550538269296707964977225309511803690591013952620204287493238103701475634476522938629 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F02AtanShifted.hi) = N3.frac (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (15388800558910316452396452622160582963807997767271457130020367476140780299340993701845311654670988224645486096786081662808854877201822340703636648204164859 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F02AtanShifted.lo) = N3.frac (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082F02AtanPositive.lo = N3.frac (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8e8cd67dcaaebb6
  have hBridge46 : q11EdgeS000G020082F02AtanPositive.hi = N3.frac (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a93d44e610eca6d2
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F02AtanShifted.hi) = q11EdgeS000G020082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F02AtanShifted.lo) = q11EdgeS000G020082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082F02AtanValue_exact : atanI q11EdgeS000G020082F02AtanArgument = q11EdgeS000G020082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082F02AtanArgument q11EdgeS000G020082F02AtanMagnitude q11EdgeS000G020082F02AtanPositive q11EdgeS000G020082F02AtanValue
    q11EdgeS000G020082F02AtanMagnitude_exact q11EdgeS000G020082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F02AtanArgument = N3.frac (24534905093148088200949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (24534905093148088200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24534905093148088200949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F02AtanPositive.lo = N3.frac (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8e8cd67dcaaebb6
  have hBridge10 : q11EdgeS000G020082F02AtanPositive.hi = N3.frac (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a93d44e610eca6d2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1719040327832 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20240359514315407011910489397103757280203863740561105320459921506002496172693446883876943544343022270259804779915675709078484119710150850113406291523251749133473697234944 rfl
  have hInt13 : (62535727198668750756726001592683938546284364942415564536161192136293252657575763472808507131493521847823912561115956597356276635804312279611825133098858050966603379264719 : Int) * 1099511627776 < ((1719040327832 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19757980311173338250335639588790123962091774541776637041268284786285466842456446053600514492988887657816825723156683068756311703073434091859028475529548250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G020082F02AtanPositive.lo) = N3.frac (1719040327832) 1099511627776 := root129_rdn_cert (1719040327832 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1719040327834 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20240359734208606872195153887907731452693930493387349564367195218466675765348904604007604128664971466640566922313535393592798424628825324291625552105223023354471207927807 rfl
  have hInt17 : (62535727198705129035076988417784756709072617986592878490798952740717250486724440430990807491204172765284550516857194374180868326680961788664649583486556298132825416381233 : Int) * 1099511627776 ≤ (1719040327834 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19757980091280138390050975097986149789601707788950392797361011073821287249800988333469853908666938461436063580758823384241997398154759617680809214947576976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G020082F02AtanPositive.hi) = N3.frac (1719040327834) 1099511627776 := root129_rup_cert (1719040327834 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082F02AtanValue.lo = N3.frac (214880040979) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G020082F02AtanValue.hi = N3.frac (859520163917) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719040327832 : Int) * 137438953472 = (214880040979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082F02AtanPositive.lo) = q11EdgeS000G020082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719040327834 : Int) * 549755813888 = (859520163917 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082F02AtanPositive.hi) = q11EdgeS000G020082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082F02 : EV := ⟨⟨((1623340883309 : Rat) / 549755813888), ((811670441681 : Rat) / 274877906944)⟩, ⟨((3497411427609 : Rat) / 2199023255552), ((874352856913 : Rat) / 549755813888)⟩, ⟨((214880040979 : Rat) / 137438953472), ((859520163917 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G020082F02AtU_exact : edge q11EdgeS000G020082F02U q11EdgeS000G020082Y = q11EdgeS000G020082F02 := by
  refine q11Edge082_exact q11EdgeS000G020082F02U q11EdgeS000G020082Y q11EdgeS000G020082F02LogArgument q11EdgeS000G020082F02AtanArgument q11EdgeS000G020082F02LogValue q11EdgeS000G020082F02AtanValue q11EdgeS000G020082F02
    q11EdgeS000G020082F02LogArgument_exact q11EdgeS000G020082F02AtanArgument_exact q11EdgeS000G020082F02LogValue_exact q11EdgeS000G020082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F02U = N3.frac (24534905093148088200949) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (24534905093148088200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24534905093148088200949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082F02LogValue.lo = N3.frac (3497411427609) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082F02LogValue.hi = N3.frac (874352856913) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497411427609 : Int) * (2199023255552 : Int) = (3497411427609 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.lo) = N3.frac (3497411427609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (874352856913 : Int) * (549755813888 : Int) = (874352856913 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.hi) = N3.frac (874352856913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082F02AtanValue.lo = N3.frac (214880040979) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G020082F02AtanValue.hi = N3.frac (859520163917) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497411427609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298388172057 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298388172057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (379235688391273780073663037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24534905093148088200949 : Int) * (1298388172057 : Int) * (379235688391273780073663037440000 : Int) = (1098476916396018122580495924230417 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.lo) - (1 : Rat))) = N3.frac (1098476916396018122580495924230417) (379235688391273780073663037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074007320639349572474241024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (214880040979 : Int) * (1074007320639349572474241024 : Int) = (60450677136493782375703125 : Int) * 1000247263013710801 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.lo) = N3.frac (60450677136493782375703125) (1074007320639349572474241024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (379235688391273780073663037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074007320639349572474241024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1098476916396018122580495924230417 : Int) * 1074007320639349572474241024 + (60450677136493782375703125 : Int) * 379235688391273780073663037440000) * (10997834963346939622136228085760000 : Int) = (32474845509362221886361581802682093 : Int) * 379235688391273780073663037440000 * 1074007320639349572474241024 := rfl
  have hBridge57 : ((q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.lo)) = N3.frac (32474845509362221886361581802682093) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((874352856913 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324597043025 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.hi) - (1 : Rat)) = N3.frac (324597043025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109978349633469396221362280857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24534905093148088200949 : Int) * (324597043025 : Int) * (109978349633469396221362280857600 : Int) = (318558305765395264738397495953229 : Int) * 5001236315068554005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.hi) - (1 : Rat))) = N3.frac (318558305765395264738397495953229) (109978349633469396221362280857600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (859520163917 : Int) * (4296029282557398289896964096 : Int) = (241802708546256452406796875 : Int) * 1000247263013710801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.hi) = N3.frac (241802708546256452406796875) (4296029282557398289896964096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109978349633469396221362280857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2972387827931605303280061644800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((318558305765395264738397495953229 : Int) * 4296029282557398289896964096 + (241802708546256452406796875 : Int) * 109978349633469396221362280857600) * (2972387827931605303280061644800 : Int) = (8776985273085930538378689079817 : Int) * 109978349633469396221362280857600 * 4296029282557398289896964096 := rfl
  have hBridge77 : ((q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.hi)) = N3.frac (8776985273085930538378689079817) (2972387827931605303280061644800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3246681766618 : Int) * 10997834963346939622136228085760000 ≤ (32474845509362221886361581802682093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 531223432485721442903307916935168 rfl
  have hInt80 : (32474845509362221886361581802682093 : Int) * 1099511627776 < ((3246681766618 : Int)+1) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10466611530861218179232920168824831 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.lo))) = N3.frac (3246681766618) 1099511627776 := root129_rdn_cert (3246681766618 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2972387827931605303280061644800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3246681766724 : Int)-1) * 2972387827931605303280061644800 < (8776985273085930538378689079817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1766536113593702258971972206591 rfl
  have hInt84 : (8776985273085930538378689079817 : Int) * 1099511627776 ≤ (3246681766724 : Int) * 2972387827931605303280061644800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1205851714337903044308089438208 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.hi))) = N3.frac (3246681766724) 1099511627776 := root129_rup_cert (3246681766724 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082F02.g.lo = N3.frac (1623340883309) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3246681766618 : Int) * 549755813888 = (1623340883309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.lo))) = q11EdgeS000G020082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082F02.g.hi = N3.frac (811670441681) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3246681766724 : Int) * 274877906944 = (811670441681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F02AtanValue.hi))) = q11EdgeS000G020082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082F02.l.lo = N3.frac (3497411427609) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497411427609 : Int) * 2199023255552 = (3497411427609 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.lo) = q11EdgeS000G020082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082F02.l.hi = N3.frac (874352856913) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (874352856913 : Int) * 549755813888 = (874352856913 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F02LogValue.hi) = q11EdgeS000G020082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082F02.a.lo = N3.frac (214880040979) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214880040979 : Int) * 137438953472 = (214880040979 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G020082F02AtanValue.lo = q11EdgeS000G020082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082F02.a.hi = N3.frac (859520163917) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859520163917 : Int) * 549755813888 = (859520163917 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G020082F02AtanValue.hi = q11EdgeS000G020082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082F02_exact : edge (q11EdgeS000G020082X + frequencyEdge 2) q11EdgeS000G020082Y = q11EdgeS000G020082F02 := by
  rw [q11EdgeS000G020082F02U_exact]
  exact q11EdgeS000G020082F02AtU_exact

end Li2Lean.P0.Q11Data
end
