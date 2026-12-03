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
def q11EdgeS000G020082F04U : Rat := ((34537377723285196210949 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082F04LogArgument : Rat := ((1192862876800131543542611839456993666507480601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082F04AtanArgument : Rat := ((34537377723285196210949 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082F04U_exact : q11EdgeS000G020082X + frequencyEdge 4 = q11EdgeS000G020082F04U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 2 + (9 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (34537377723285196210949 : Int) * 5001236315068554005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G020082X + frequencyEdge 4) = N3.frac (34537377723285196210949) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082F04U = N3.frac (34537377723285196210949) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34537377723285196210949 : Int) * 5001236315068554005000 = (34537377723285196210949 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X + frequencyEdge 4) = q11EdgeS000G020082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082F04LogArgument_exact : q11EdgeS000G020082F04U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082F04LogArgument := by
  have hBridge1 : q11EdgeS000G020082F04U = N3.frac (34537377723285196210949) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34537377723285196210949 : Int) * (34537377723285196210949 : Int) * (25012364679160488783694082801601540025000000 : Int) = (1192830460000876523254509339456993666507480601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082F04U * q11EdgeS000G020082F04U) = N3.frac (1192830460000876523254509339456993666507480601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04U ^ 2) = (q11EdgeS000G020082F04U * q11EdgeS000G020082F04U) := pow_two q11EdgeS000G020082F04U
  have hBridge8 : (q11EdgeS000G020082F04U ^ 2) = N3.frac (1192830460000876523254509339456993666507480601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192830460000876523254509339456993666507480601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (1192862876800131543542611839456993666507480601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082F04U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (1192862876800131543542611839456993666507480601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082F04LogArgument = N3.frac (1192862876800131543542611839456993666507480601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192862876800131543542611839456993666507480601 : Int) * 25012364679160488783694082801601540025000000 = (1192862876800131543542611839456993666507480601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082F04U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082F04AtanArgument_exact : q11EdgeS000G020082F04U / q11EdgeS000G020082Y = q11EdgeS000G020082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G020082F04U = N3.frac (34537377723285196210949) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34537377723285196210949 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (34537377723285196210949 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082F04U / q11EdgeS000G020082Y) = N3.frac (34537377723285196210949) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082F04AtanArgument = N3.frac (34537377723285196210949) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34537377723285196210949 : Int) * 180046658550000000000 = (34537377723285196210949 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082F04U / q11EdgeS000G020082Y) = q11EdgeS000G020082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082F04LogK : Int := 6
def q11EdgeS000G020082F04LogDown : Rat := ((204830975007 : Rat) / 274877906944)
def q11EdgeS000G020082F04LogUp : Rat := ((819323900029 : Rat) / 1099511627776)
def q11EdgeS000G020082F04LogY : Rat := ((-70046931937 : Rat) / 479708881951)
theorem q11EdgeS000G020082F04LogK_exact : logRed q11EdgeS000G020082F04LogArgument = q11EdgeS000G020082F04LogK := by
  have hBridge1 : q11EdgeS000G020082F04LogArgument = N3.frac (1192862876800131543542611839456993666507480601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4575450606071932201586377532483411547120599 : Int) * 1192862876800131543542611839456993666507480601 + (218207484283291606607039621348537714177295816 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082F04LogArgument.num = (1192862876800131543542611839456993666507480601 : Int) ∧ q11EdgeS000G020082F04LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (-4575450606071932201586377532483411547120599) (218207484283291606607039621348537714177295816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192862876800131543542611839456993666507480601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192862876800131543542611839456993666507480601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192862876800131543542611839456993666507480601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800395669733135641078210649651249280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1192862876800131543542611839456993666507480601 : Int) * 1 * (800395669733135641078210649651249280800000000 : Int) = (1192862876800131543542611839456993666507480601 : Int) * 25012364679160488783694082801601540025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192862876800131543542611839456993666507480601) (800395669733135641078210649651249280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800395669733135641078210649651249280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800395669733135641078210649651249280799999999 rfl
  have hInt41 : (4 : Int) * 800395669733135641078210649651249280800000000 < (1192862876800131543542611839456993666507480601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377005951467852066314992919765983876322441802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G020082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G020082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192862876800131543542611839456993666507480601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G020082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G020082F04LogDown_exact : rdn (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK) = q11EdgeS000G020082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogArgument = N3.frac (1192862876800131543542611839456993666507480601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600791339466271282156421299302498561600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192862876800131543542611839456993666507480601 : Int) * 1 * (1600791339466271282156421299302498561600000000 : Int) = (1192862876800131543542611839456993666507480601 : Int) * 25012364679160488783694082801601540025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK) = N3.frac (1192862876800131543542611839456993666507480601) (1600791339466271282156421299302498561600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600791339466271282156421299302498561600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819323900028 : Int) * 1600791339466271282156421299302498561600000000 ≤ (1192862876800131543542611839456993666507480601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1523316792005460331918492593990288761452773376 rfl
  have hInt18 : (1192862876800131543542611839456993666507480601 : Int) * 1099511627776 < ((819323900028 : Int)+1) * 1600791339466271282156421299302498561600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77474547460810950237928705312209800147226623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK)) = N3.frac (819323900028) 1099511627776 := root129_rdn_cert (819323900028 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F04LogDown = N3.frac (204830975007) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819323900028 : Int) * 274877906944 = (204830975007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK)) = q11EdgeS000G020082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F04LogUp_exact : rup (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK) = q11EdgeS000G020082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogArgument = N3.frac (1192862876800131543542611839456993666507480601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600791339466271282156421299302498561600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192862876800131543542611839456993666507480601 : Int) * 1 * (1600791339466271282156421299302498561600000000 : Int) = (1192862876800131543542611839456993666507480601 : Int) * 25012364679160488783694082801601540025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK) = N3.frac (1192862876800131543542611839456993666507480601) (1600791339466271282156421299302498561600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600791339466271282156421299302498561600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819323900029 : Int)-1) * 1600791339466271282156421299302498561600000000 < (1192862876800131543542611839456993666507480601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1523316792005460331918492593990288761452773375 rfl
  have hInt18 : (1192862876800131543542611839456993666507480601 : Int) * 1099511627776 ≤ (819323900029 : Int) * 1600791339466271282156421299302498561600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77474547460810950237928705312209800147226624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK)) = N3.frac (819323900029) 1099511627776 := root129_rup_cert (819323900029 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F04LogUp = N3.frac (819323900029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819323900029 : Int) * 1099511627776 = (819323900029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082F04LogArgument / pow2z q11EdgeS000G020082F04LogK)) = q11EdgeS000G020082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F04LogY_exact : logCoordinate q11EdgeS000G020082F04LogDown = q11EdgeS000G020082F04LogY := by
  have hBridge1 : q11EdgeS000G020082F04LogDown = N3.frac (204830975007) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204830975007 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70046931937 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082F04LogDown - (1 : Rat)) = N3.frac (-70046931937) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204830975007 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479708881951 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082F04LogDown + (1 : Rat)) = N3.frac (479708881951) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70046931937 : Int) * 274877906944 * (479708881951 : Int) = (-70046931937 : Int) * 274877906944 * (479708881951 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082F04LogDown - (1 : Rat)) / (q11EdgeS000G020082F04LogDown + (1 : Rat))) = N3.frac (-70046931937) (479708881951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082F04LogDown = ((q11EdgeS000G020082F04LogDown - (1 : Rat)) / (q11EdgeS000G020082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082F04LogDown = N3.frac (-70046931937) (479708881951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt23 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70046931937 : Int) * 479708881951 = (-70046931937 : Int) * 479708881951 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082F04LogDown = q11EdgeS000G020082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082F04LogH0 : Rat := ((2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708 : Rat) / 2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465)
def q11EdgeS000G020082F04LogH1 : Rat := ((3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347 : Rat) / 9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465)
def q11EdgeS000G020082F04LogH2 : Rat := ((8575788656994468915639474503653332001019410098166302016281134410940284768 : Rat) / 42225013464629557750793289324207799461037743202868314893356704982921931465)
def q11EdgeS000G020082F04LogH3 : Rat := ((5331051744827071540002865636577820983091163660655 : Rat) / 36698158590472326828661516537475200921628452311093)
def q11EdgeS000G020082F04LogH4 : Rat := ((2575485879713543384378132 : Rat) / 22781940530845166903073699)
def q11EdgeS000G020082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F04LogP1 : Rat := ((4906572673786710571969 : Rat) / 230120611422678453566401)
def q11EdgeS000G020082F04LogP2 : Rat := ((24074455403150470117585503930321791128536961 : Rat) / 52955495801547369161127729491306206236116092801)
def q11EdgeS000G020082F04LogP3 : Rat := ((118123065017394923366102819156227930929979837134022615586467046209 : Rat) / 12186151072043162410041353340319711244166736855084650762873507931579201)
def q11EdgeS000G020082F04LogP4 : Rat := ((579579402958280864679615402075912555305229990833243867961887475161918550956052343115521 : Rat) / 2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601)
def q11EdgeS000G020082F04LogP5 : Rat := ((2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849 : Rat) / 645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001)
def q11EdgeS000G020082F04LogP6 : Rat := ((13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681 : Rat) / 148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401)
theorem q11EdgeS000G020082F04LogH6_exact : hsum (q11EdgeS000G020082F04LogY ^ 2) 6 0 = q11EdgeS000G020082F04LogH6 := by
  have hBridge1 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt2 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge6 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge8 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082F04LogH5_exact : hsum (q11EdgeS000G020082F04LogY ^ 2) 5 1 = q11EdgeS000G020082F04LogH5 := by
  have hBridge1 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt2 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge6 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge8 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4906572673786710571969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230120611422678453566401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH6)) = q11EdgeS000G020082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 5 0 q11EdgeS000G020082F04LogH6 q11EdgeS000G020082F04LogH5 q11EdgeS000G020082F04LogH6_exact hBridge32
theorem q11EdgeS000G020082F04LogH4_exact : hsum (q11EdgeS000G020082F04LogY ^ 2) 4 2 = q11EdgeS000G020082F04LogH4 := by
  have hBridge1 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt2 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge6 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge8 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogH4 = N3.frac (2575485879713543384378132) (22781940530845166903073699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2531326725649462989230411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4906572673786710571969 : Int) * (1 : Int) * (2531326725649462989230411 : Int) = (4906572673786710571969 : Int) * 230120611422678453566401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH5) = N3.frac (4906572673786710571969) (2531326725649462989230411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2531326725649462989230411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22781940530845166903073699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2531326725649462989230411 + (4906572673786710571969 : Int) * 9) * (22781940530845166903073699 : Int) = (2575485879713543384378132 : Int) * 9 * 2531326725649462989230411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH5)) = N3.frac (2575485879713543384378132) (22781940530845166903073699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22781940530845166903073699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22781940530845166903073699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2575485879713543384378132 : Int) * 22781940530845166903073699 = (2575485879713543384378132 : Int) * 22781940530845166903073699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH5)) = q11EdgeS000G020082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 4 1 q11EdgeS000G020082F04LogH5 q11EdgeS000G020082F04LogH4 q11EdgeS000G020082F04LogH5_exact hBridge32
theorem q11EdgeS000G020082F04LogH3_exact : hsum (q11EdgeS000G020082F04LogY ^ 2) 3 3 = q11EdgeS000G020082F04LogH3 := by
  have hBridge1 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt2 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge6 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge8 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogH3 = N3.frac (5331051744827071540002865636577820983091163660655) (36698158590472326828661516537475200921628452311093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F04LogH4 = N3.frac (2575485879713543384378132) (22781940530845166903073699) := rfl
  have hInt19 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22781940530845166903073699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5242594084353189546951645219639314417375493187299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4906572673786710571969 : Int) * (2575485879713543384378132 : Int) * (5242594084353189546951645219639314417375493187299 : Int) = (12636808639125999007317202419786652245095781908 : Int) * 230120611422678453566401 * 22781940530845166903073699 := rfl
  have hBridge23 : ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH4) = N3.frac (12636808639125999007317202419786652245095781908) (5242594084353189546951645219639314417375493187299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5242594084353189546951645219639314417375493187299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36698158590472326828661516537475200921628452311093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5242594084353189546951645219639314417375493187299 + (12636808639125999007317202419786652245095781908 : Int) * 7) * (36698158590472326828661516537475200921628452311093 : Int) = (5331051744827071540002865636577820983091163660655 : Int) * 7 * 5242594084353189546951645219639314417375493187299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH4)) = N3.frac (5331051744827071540002865636577820983091163660655) (36698158590472326828661516537475200921628452311093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36698158590472326828661516537475200921628452311093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36698158590472326828661516537475200921628452311093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5331051744827071540002865636577820983091163660655 : Int) * 36698158590472326828661516537475200921628452311093 = (5331051744827071540002865636577820983091163660655 : Int) * 36698158590472326828661516537475200921628452311093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH4)) = q11EdgeS000G020082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 3 2 q11EdgeS000G020082F04LogH4 q11EdgeS000G020082F04LogH3 q11EdgeS000G020082F04LogH4_exact hBridge32
theorem q11EdgeS000G020082F04LogH2_exact : hsum (q11EdgeS000G020082F04LogY ^ 2) 2 4 = q11EdgeS000G020082F04LogH2 := by
  have hBridge1 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt2 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge6 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge8 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogH2 = N3.frac (8575788656994468915639474503653332001019410098166302016281134410940284768) (42225013464629557750793289324207799461037743202868314893356704982921931465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F04LogH3 = N3.frac (5331051744827071540002865636577820983091163660655) (36698158590472326828661516537475200921628452311093) := rfl
  have hInt19 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36698158590472326828661516537475200921628452311093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8445002692925911550158657864841559892207548640573662978671340996584386293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4906572673786710571969 : Int) * (5331051744827071540002865636577820983091163660655 : Int) * (8445002692925911550158657864841559892207548640573662978671340996584386293 : Int) = (26157192813711473096163327762354421762372291518527807521958682871179695 : Int) * 230120611422678453566401 * 36698158590472326828661516537475200921628452311093 := rfl
  have hBridge23 : ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH3) = N3.frac (26157192813711473096163327762354421762372291518527807521958682871179695) (8445002692925911550158657864841559892207548640573662978671340996584386293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8445002692925911550158657864841559892207548640573662978671340996584386293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42225013464629557750793289324207799461037743202868314893356704982921931465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8445002692925911550158657864841559892207548640573662978671340996584386293 + (26157192813711473096163327762354421762372291518527807521958682871179695 : Int) * 5) * (42225013464629557750793289324207799461037743202868314893356704982921931465 : Int) = (8575788656994468915639474503653332001019410098166302016281134410940284768 : Int) * 5 * 8445002692925911550158657864841559892207548640573662978671340996584386293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH3)) = N3.frac (8575788656994468915639474503653332001019410098166302016281134410940284768) (42225013464629557750793289324207799461037743202868314893356704982921931465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42225013464629557750793289324207799461037743202868314893356704982921931465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42225013464629557750793289324207799461037743202868314893356704982921931465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8575788656994468915639474503653332001019410098166302016281134410940284768 : Int) * 42225013464629557750793289324207799461037743202868314893356704982921931465 = (8575788656994468915639474503653332001019410098166302016281134410940284768 : Int) * 42225013464629557750793289324207799461037743202868314893356704982921931465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH3)) = q11EdgeS000G020082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 2 3 q11EdgeS000G020082F04LogH3 q11EdgeS000G020082F04LogH2 q11EdgeS000G020082F04LogH3_exact hBridge32
theorem q11EdgeS000G020082F04LogH1_exact : hsum (q11EdgeS000G020082F04LogY ^ 2) 1 5 = q11EdgeS000G020082F04LogH1 := by
  have hBridge1 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt2 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge6 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge8 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogH1 = N3.frac (3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347) (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F04LogH2 = N3.frac (8575788656994468915639474503653332001019410098166302016281134410940284768) (42225013464629557750793289324207799461037743202868314893356704982921931465) := rfl
  have hInt19 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42225013464629557750793289324207799461037743202868314893356704982921931465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4906572673786710571969 : Int) * (8575788656994468915639474503653332001019410098166302016281134410940284768 : Int) * (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) = (42077730280579095093053968912797799657761950928857656291949201083469682680241944184937018468192 : Int) * 230120611422678453566401 * 42225013464629557750793289324207799461037743202868314893356704982921931465 := rfl
  have hBridge23 : ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH2) = N3.frac (42077730280579095093053968912797799657761950928857656291949201083469682680241944184937018468192) (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 + (42077730280579095093053968912797799657761950928857656291949201083469682680241944184937018468192 : Int) * 3) * (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) = (3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347 : Int) * 3 * 9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH2)) = N3.frac (3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347) (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347 : Int) * 9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 = (3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347 : Int) * 9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH2)) = q11EdgeS000G020082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 1 4 q11EdgeS000G020082F04LogH2 q11EdgeS000G020082F04LogH1 q11EdgeS000G020082F04LogH2_exact hBridge32
theorem q11EdgeS000G020082F04LogH0_exact : hsum (q11EdgeS000G020082F04LogY ^ 2) 0 6 = q11EdgeS000G020082F04LogH0 := by
  have hBridge1 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt2 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge6 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge8 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F04LogH0 = N3.frac (2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708) (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F04LogH1 = N3.frac (3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347) (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465) := rfl
  have hInt19 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4906572673786710571969 : Int) * (3281026368884373798867193640094660831952466668646005146268791894851945648445871805994999868037347 : Int) * (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) = (16098594323541704109549367566421067244130167945730221205210728931412484677359384990617576331581830282956271779823326243 : Int) * 230120611422678453566401 * 9716845915811384111322419013545589096884114153151442469930528081305427897296889585430188548707465 := rfl
  have hBridge23 : ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH1) = N3.frac (16098594323541704109549367566421067244130167945730221205210728931412484677359384990617576331581830282956271779823326243) (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 + (16098594323541704109549367566421067244130167945730221205210728931412484677359384990617576331581830282956271779823326243 : Int) * 1) * (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) = (2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708 : Int) * 1 * 2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH1)) = N3.frac (2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708) (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708 : Int) * 2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 = (2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708 : Int) * 2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F04LogY ^ 2) * q11EdgeS000G020082F04LogH1)) = q11EdgeS000G020082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 0 5 q11EdgeS000G020082F04LogH1 q11EdgeS000G020082F04LogH0 q11EdgeS000G020082F04LogH1_exact hBridge32
theorem q11EdgeS000G020082F04LogP0_exact : (q11EdgeS000G020082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F04LogP0 := by
  have hBridge1 : q11EdgeS000G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082F04LogP1_exact : (q11EdgeS000G020082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F04LogP1 := by
  have hBridge1 : q11EdgeS000G020082F04LogP1 = N3.frac (4906572673786710571969) (230120611422678453566401) := rfl
  have hBridge2 : q11EdgeS000G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt4 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge8 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge10 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4906572673786710571969 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 1 * 230120611422678453566401 := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogP0 * (q11EdgeS000G020082F04LogY ^ 2)) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4906572673786710571969 : Int) * 230120611422678453566401 = (4906572673786710571969 : Int) * 230120611422678453566401 := rfl
  have hBridge19 : (q11EdgeS000G020082F04LogP0 * (q11EdgeS000G020082F04LogY ^ 2)) = q11EdgeS000G020082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 0 q11EdgeS000G020082F04LogP0 q11EdgeS000G020082F04LogP1 q11EdgeS000G020082F04LogP0_exact hBridge19
theorem q11EdgeS000G020082F04LogP2_exact : (q11EdgeS000G020082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F04LogP2 := by
  have hBridge1 : q11EdgeS000G020082F04LogP2 = N3.frac (24074455403150470117585503930321791128536961) (52955495801547369161127729491306206236116092801) := rfl
  have hBridge2 : q11EdgeS000G020082F04LogP1 = N3.frac (4906572673786710571969) (230120611422678453566401) := rfl
  have hBridge3 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt4 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge8 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge10 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge9.trans hBridge8
  have hInt11 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52955495801547369161127729491306206236116092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4906572673786710571969 : Int) * (4906572673786710571969 : Int) * (52955495801547369161127729491306206236116092801 : Int) = (24074455403150470117585503930321791128536961 : Int) * 230120611422678453566401 * 230120611422678453566401 := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogP1 * (q11EdgeS000G020082F04LogY ^ 2)) = N3.frac (24074455403150470117585503930321791128536961) (52955495801547369161127729491306206236116092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52955495801547369161127729491306206236116092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52955495801547369161127729491306206236116092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24074455403150470117585503930321791128536961 : Int) * 52955495801547369161127729491306206236116092801 = (24074455403150470117585503930321791128536961 : Int) * 52955495801547369161127729491306206236116092801 := rfl
  have hBridge19 : (q11EdgeS000G020082F04LogP1 * (q11EdgeS000G020082F04LogY ^ 2)) = q11EdgeS000G020082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 1 q11EdgeS000G020082F04LogP1 q11EdgeS000G020082F04LogP2 q11EdgeS000G020082F04LogP1_exact hBridge19
theorem q11EdgeS000G020082F04LogP3_exact : (q11EdgeS000G020082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F04LogP3 := by
  have hBridge1 : q11EdgeS000G020082F04LogP3 = N3.frac (118123065017394923366102819156227930929979837134022615586467046209) (12186151072043162410041353340319711244166736855084650762873507931579201) := rfl
  have hBridge2 : q11EdgeS000G020082F04LogP2 = N3.frac (24074455403150470117585503930321791128536961) (52955495801547369161127729491306206236116092801) := rfl
  have hBridge3 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt4 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge8 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge10 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge9.trans hBridge8
  have hInt11 : (52955495801547369161127729491306206236116092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12186151072043162410041353340319711244166736855084650762873507931579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24074455403150470117585503930321791128536961 : Int) * (4906572673786710571969 : Int) * (12186151072043162410041353340319711244166736855084650762873507931579201 : Int) = (118123065017394923366102819156227930929979837134022615586467046209 : Int) * 52955495801547369161127729491306206236116092801 * 230120611422678453566401 := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogP2 * (q11EdgeS000G020082F04LogY ^ 2)) = N3.frac (118123065017394923366102819156227930929979837134022615586467046209) (12186151072043162410041353340319711244166736855084650762873507931579201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12186151072043162410041353340319711244166736855084650762873507931579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12186151072043162410041353340319711244166736855084650762873507931579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118123065017394923366102819156227930929979837134022615586467046209 : Int) * 12186151072043162410041353340319711244166736855084650762873507931579201 = (118123065017394923366102819156227930929979837134022615586467046209 : Int) * 12186151072043162410041353340319711244166736855084650762873507931579201 := rfl
  have hBridge19 : (q11EdgeS000G020082F04LogP2 * (q11EdgeS000G020082F04LogY ^ 2)) = q11EdgeS000G020082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 2 q11EdgeS000G020082F04LogP2 q11EdgeS000G020082F04LogP3 q11EdgeS000G020082F04LogP2_exact hBridge19
theorem q11EdgeS000G020082F04LogP4_exact : (q11EdgeS000G020082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F04LogP4 := by
  have hBridge1 : q11EdgeS000G020082F04LogP4 = N3.frac (579579402958280864679615402075912555305229990833243867961887475161918550956052343115521) (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601) := rfl
  have hBridge2 : q11EdgeS000G020082F04LogP3 = N3.frac (118123065017394923366102819156227930929979837134022615586467046209) (12186151072043162410041353340319711244166736855084650762873507931579201) := rfl
  have hBridge3 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt4 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge8 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge10 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge9.trans hBridge8
  have hInt11 : (12186151072043162410041353340319711244166736855084650762873507931579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118123065017394923366102819156227930929979837134022615586467046209 : Int) * (4906572673786710571969 : Int) * (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 : Int) = (579579402958280864679615402075912555305229990833243867961887475161918550956052343115521 : Int) * 12186151072043162410041353340319711244166736855084650762873507931579201 * 230120611422678453566401 := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogP3 * (q11EdgeS000G020082F04LogY ^ 2)) = N3.frac (579579402958280864679615402075912555305229990833243867961887475161918550956052343115521) (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (579579402958280864679615402075912555305229990833243867961887475161918550956052343115521 : Int) * 2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 = (579579402958280864679615402075912555305229990833243867961887475161918550956052343115521 : Int) * 2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 := rfl
  have hBridge19 : (q11EdgeS000G020082F04LogP3 * (q11EdgeS000G020082F04LogY ^ 2)) = q11EdgeS000G020082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 3 q11EdgeS000G020082F04LogP3 q11EdgeS000G020082F04LogP4 q11EdgeS000G020082F04LogP3_exact hBridge19
theorem q11EdgeS000G020082F04LogP5_exact : (q11EdgeS000G020082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F04LogP5 := by
  have hBridge1 : q11EdgeS000G020082F04LogP5 = N3.frac (2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849) (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001) := rfl
  have hBridge2 : q11EdgeS000G020082F04LogP4 = N3.frac (579579402958280864679615402075912555305229990833243867961887475161918550956052343115521) (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601) := rfl
  have hBridge3 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt4 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge8 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge10 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge9.trans hBridge8
  have hInt11 : (2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (579579402958280864679615402075912555305229990833243867961887475161918550956052343115521 : Int) * (4906572673786710571969 : Int) * (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 : Int) = (2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849 : Int) * 2804284535587701042228692356001613014973770318369824666646617050881797372957255291610444025601 * 230120611422678453566401 := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogP4 * (q11EdgeS000G020082F04LogY ^ 2)) = N3.frac (2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849) (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849 : Int) * 645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 = (2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849 : Int) * 645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 := rfl
  have hBridge19 : (q11EdgeS000G020082F04LogP4 * (q11EdgeS000G020082F04LogY ^ 2)) = q11EdgeS000G020082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 4 q11EdgeS000G020082F04LogP4 q11EdgeS000G020082F04LogP5 q11EdgeS000G020082F04LogP4_exact hBridge19
theorem q11EdgeS000G020082F04LogP6_exact : (q11EdgeS000G020082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F04LogP6 := by
  have hBridge1 : q11EdgeS000G020082F04LogP6 = N3.frac (13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681) (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401) := rfl
  have hBridge2 : q11EdgeS000G020082F04LogP5 = N3.frac (2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849) (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001) := rfl
  have hBridge3 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hInt4 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge8 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge10 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge9.trans hBridge8
  have hInt11 : (645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2843748460844717493298572501672628138300325723344240693952131201394394222250174674798262631392347165351430849 : Int) * (4906572673786710571969 : Int) * (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 : Int) = (13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681 : Int) * 645323671932603658785385974291241519258376808442377263291624290906357154006569408285916168776930476018570181797432001 * 230120611422678453566401 := rfl
  have hBridge15 : (q11EdgeS000G020082F04LogP5 * (q11EdgeS000G020082F04LogY ^ 2)) = N3.frac (13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681) (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681 : Int) * 148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 = (13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681 : Int) * 148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 := rfl
  have hBridge19 : (q11EdgeS000G020082F04LogP5 * (q11EdgeS000G020082F04LogY ^ 2)) = q11EdgeS000G020082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04LogY ^ 2) 5 q11EdgeS000G020082F04LogP5 q11EdgeS000G020082F04LogP6 q11EdgeS000G020082F04LogP5_exact hBridge19
def q11EdgeS000G020082F04LogPositive : QI := ⟨((2124663936111 : Rat) / 549755813888), ((2124663936143 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082F04LogPositive_exact : logPos q11EdgeS000G020082F04LogArgument q11EdgeS000G020082F04LogK = q11EdgeS000G020082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082F04LogArgument q11EdgeS000G020082F04LogK q11EdgeS000G020082F04LogDown q11EdgeS000G020082F04LogUp q11EdgeS000G020082F04LogY q11EdgeS000G020082F04LogH0 q11EdgeS000G020082F04LogP6 q11EdgeS000G020082F04LogPositive
    q11EdgeS000G020082F04LogDown_exact q11EdgeS000G020082F04LogUp_exact q11EdgeS000G020082F04LogY_exact q11EdgeS000G020082F04LogH0_exact q11EdgeS000G020082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F04LogDown = N3.frac (204830975007) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082F04LogUp = N3.frac (819323900029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082F04LogY = N3.frac (-70046931937) (479708881951) := rfl
  have hBridge7 : q11EdgeS000G020082F04LogH0 = N3.frac (2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708) (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465) := rfl
  have hBridge8 : q11EdgeS000G020082F04LogP6 = N3.frac (13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681) (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204830975007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204830975006 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479708881951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479708881950 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70046931937 : Int) * 1 < (0 : Int) * 479708881951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70046931936 rfl
  have hBridge16 : q11EdgeS000G020082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082F04LogY) = N3.frac (70046931937) (479708881951) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70046931937) (479708881951))
  have hInt18 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70046931937 : Int) * (2252145117570013381800911768485572931474405809198567438510688896921940023310122384701317101143645929687301951707925209708 : Int) * (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 : Int) = (-157755855762673590187187661131651228697437268774449461883262657809672741614800336124313289058063111296833527504452298067902727644396 : Int) * 479708881951 * 2236046523246471677691362400919151864230275641252837217305478167990527538632762999710699524812064099404345679928101883465 := rfl
  have hBridge22 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0) = N3.frac (-157755855762673590187187661131651228697437268774449461883262657809672741614800336124313289058063111296833527504452298067902727644396) (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-157755855762673590187187661131651228697437268774449461883262657809672741614800336124313289058063111296833527504452298067902727644396 : Int) * (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 : Int) = (-315511711525347180374375322263302457394874537548898923766525315619345483229600672248626578116126222593667055008904596135805455288792 : Int) * 1 * 1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) = N3.frac (-315511711525347180374375322263302457394874537548898923766525315619345483229600672248626578116126222593667055008904596135805455288792) (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71237861722887132427933299321965769804215579955417625076099807716240418621493974569849108857053422999645893655142948073611859828764861168064856043560351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70046931937 : Int) * (13953058489103708327190947566661303912757331353033502446191234574693480802837310637778521039687462307272495498455629359109341271681 : Int) * (71237861722887132427933299321965769804215579955417625076099807716240418621493974569849108857053422999645893655142948073611859828764861168064856043560351 : Int) = (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097 : Int) * 479708881951 * 148502277950658716482792946138576237921327076061023718554141696974861019507373149963294599171617711174785297185111172562534098095621735798401 := rfl
  have hBridge32 : ((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) = N3.frac (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097) (71237861722887132427933299321965769804215579955417625076099807716240418621493974569849108857053422999645893655142948073611859828764861168064856043560351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479708881951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70046931937 : Int) * (-70046931937 : Int) * (230120611422678453566401 : Int) = (4906572673786710571969 : Int) * 479708881951 * 479708881951 := rfl
  have hBridge37 : (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) = N3.frac (4906572673786710571969) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082F04LogY ^ 2) = (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogY) := pow_two q11EdgeS000G020082F04LogY
  have hBridge39 : (q11EdgeS000G020082F04LogY ^ 2) = N3.frac (4906572673786710571969) (230120611422678453566401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 230120611422678453566401 - (4906572673786710571969 : Int) * 1) * (230120611422678453566401 : Int) = (225214038748891742994432 : Int) * 1 * 230120611422678453566401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2)) = N3.frac (225214038748891742994432) (230120611422678453566401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (71237861722887132427933299321965769804215579955417625076099807716240418621493974569849108857053422999645893655142948073611859828764861168064856043560351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230120611422678453566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69718946300632750095359658514245013684687393426606820089991965537830663420941235556520094777181943166932138022069324242185292218694834942368322873720832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225214038748891742994432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097 : Int) * 230120611422678453566401 * (69718946300632750095359658514245013684687393426606820089991965537830663420941235556520094777181943166932138022069324242185292218694834942368322873720832 : Int) = (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097 : Int) * 71237861722887132427933299321965769804215579955417625076099807716240418621493974569849108857053422999645893655142948073611859828764861168064856043560351 * (225214038748891742994432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))) = N3.frac (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097) (69718946300632750095359658514245013684687393426606820089991965537830663420941235556520094777181943166932138022069324242185292218694834942368322873720832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69718946300632750095359658514245013684687393426606820089991965537830663420941235556520094777181943166932138022069324242185292218694834942368322873720832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097 : Int) * (34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 : Int) = (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097 : Int) * 1 * 69718946300632750095359658514245013684687393426606820089991965537830663420941235556520094777181943166932138022069324242185292218694834942368322873720832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2)))) = N3.frac (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097) (34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G020082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G020082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G020082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819323900029 : Int) * 274877906944 - (204830975007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G020082F04LogUp - q11EdgeS000G020082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819323900028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204830975007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (819323900028 : Int) = (1 : Int) * 1099511627776 * (204830975007 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082F04LogUp - q11EdgeS000G020082F04LogDown) / q11EdgeS000G020082F04LogDown) = N3.frac (1) (819323900028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1491210795874644932595192695999129459366924803846868096369272596225822523170131982736679804956391562181604063249816101846740972455417302933989128132362240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-315511711525347180374375322263302457394874537548898923766525315619345483229600672248626578116126222593667055008904596135805455288792 : Int) * 34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 - (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097 : Int) * 1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215) * (1491210795874644932595192695999129459366924803846868096369272596225822523170131982736679804956391562181604063249816101846740972455417302933989128132362240 : Int) = (-438627573036863334356881074708445173302088421202551875250423057808165394558774801801354838353997996338147570808144094292497522282858693437051658118273817 : Int) * 1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 * 34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) = N3.frac (-438627573036863334356881074708445173302088421202551875250423057808165394558774801801354838353997996338147570808144094292497522282858693437051658118273817) (1491210795874644932595192695999129459366924803846868096369272596225822523170131982736679804956391562181604063249816101846740972455417302933989128132362240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1491210795874644932595192695999129459366924803846868096369272596225822523170131982736679804956391562181604063249816101846740972455417302933989128132362240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (142212943637337201365966100311196275650684814819990930210997829077322246853841017030399303908957630365524679493886575874971482511083345693015015424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-438627573036863334356881074708445173302088421202551875250423057808165394558774801801354838353997996338147570808144094292497522282858693437051658118273817 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1491210795874644932595192695999129459366924803846868096369272596225822523170131982736679804956391562181604063249816101846740972455417302933989128132362240) * (142212943637337201365966100311196275650684814819990930210997829077322246853841017030399303908957630365524679493886575874971482511083345693015015424000000000000000000000 : Int) = (549616220440817853911685907514960835246695369308054217442168588942561003231593862287524998349585176887804484936359748958614974547029050415225103316376541999438953671223 : Int) * 1491210795874644932595192695999129459366924803846868096369272596225822523170131982736679804956391562181604063249816101846740972455417302933989128132362240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) + ((q11EdgeS000G020082F04LogK : Rat) * L2.lo)) = N3.frac (549616220440817853911685907514960835246695369308054217442168588942561003231593862287524998349585176887804484936359748958614974547029050415225103316376541999438953671223) (142212943637337201365966100311196275650684814819990930210997829077322246853841017030399303908957630365524679493886575874971482511083345693015015424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-315511711525347180374375322263302457394874537548898923766525315619345483229600672248626578116126222593667055008904596135805455288792 : Int) * 34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 + (977368938299227513329044430604460125508584575283693864329080413139555392433961214728598124147510147989769472292460358332030958998344032576097 : Int) * 1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215) * (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 : Int) = (-3947648156579195926721524487112642348153361494181356754285363244740096632911515564038043409844961411449745323321174354967283224630064402504740017980869663 : Int) * 1072651377656985659310910686194885355533082877069948114420212960794175721916198697769180605499702252521804391189026656582612443840215 * 34859473150316375047679829257122506842343696713303410044995982768915331710470617778260047388590971583466069011034662121092646109347417471184161436860416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) = N3.frac (-3947648156579195926721524487112642348153361494181356754285363244740096632911515564038043409844961411449745323321174354967283224630064402504740017980869663) (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819323900028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3947648156579195926721524487112642348153361494181356754285363244740096632911515564038043409844961411449745323321174354967283224630064402504740017980869663 : Int) * 819323900028 + (1 : Int) * 13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160) * (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 : Int) = (-3947648156562815473078693914623108626222040778503191692585548078674846212758746444347706471677649699956985504966263480702159455584394914261055182160038943 : Int) * 13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 * 819323900028 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) + ((q11EdgeS000G020082F04LogUp - q11EdgeS000G020082F04LogDown) / q11EdgeS000G020082F04LogDown)) = N3.frac (-3947648156562815473078693914623108626222040778503191692585548078674846212758746444347706471677649699956985504966263480702159455584394914261055182160038943) (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1279916492736034812293694902800766480856163333379918371898980461695900221684569153273593735180618673289722115444979182874743342599750111237135138816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3947648156562815473078693914623108626222040778503191692585548078674846212758746444347706471677649699956985504966263480702159455584394914261055182160038943 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160) * (1279916492736034812293694902800766480856163333379918371898980461695900221684569153273593735180618673289722115444979182874743342599750111237135138816000000000000000000000 : Int) = (4946545984040693904372287534235650092127265104196961545491372748348189296978533402332403624535258843782587637469409077019758592980682508212060047871930536812092632155153 : Int) * 13420897162871804393356734263992165134302323234621812867323453366032402708531187844630118244607524059634436569248344916620668752098755726405902153191260160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) + ((q11EdgeS000G020082F04LogUp - q11EdgeS000G020082F04LogDown) / q11EdgeS000G020082F04LogDown)) + ((q11EdgeS000G020082F04LogK : Rat) * L2.hi)) = N3.frac (4946545984040693904372287534235650092127265104196961545491372748348189296978533402332403624535258843782587637469409077019758592980682508212060047871930536812092632155153) (1279916492736034812293694902800766480856163333379918371898980461695900221684569153273593735180618673289722115444979182874743342599750111237135138816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (142212943637337201365966100311196275650684814819990930210997829077322246853841017030399303908957630365524679493886575874971482511083345693015015424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249327872222 : Int) * 142212943637337201365966100311196275650684814819990930210997829077322246853841017030399303908957630365524679493886575874971482511083345693015015424000000000000000000000 ≤ (549616220440817853911685907514960835246695369308054217442168588942561003231593862287524998349585176887804484936359748958614974547029050415225103316376541999438953671223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103179712795660157455696980847087336502011984262733835053298492492881109032250703163256687184640536824620025611543838902040601003358541284516459817153629788651858690048 rfl
  have hInt115 : (549616220440817853911685907514960835246695369308054217442168588942561003231593862287524998349585176887804484936359748958614974547029050415225103316376541999438953671223 : Int) * 1099511627776 < ((4249327872222 : Int)+1) * 142212943637337201365966100311196275650684814819990930210997829077322246853841017030399303908957630365524679493886575874971482511083345693015015424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39033230841677043910269119464108939148672830557257095157699336584441137821590313867142616724317093540904653882342736972930881507724804408498555606846370211348141309951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) + ((q11EdgeS000G020082F04LogK : Rat) * L2.lo))) = N3.frac (4249327872222) 1099511627776 := root129_rdn_cert (4249327872222 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1279916492736034812293694902800766480856163333379918371898980461695900221684569153273593735180618673289722115444979182874743342599750111237135138816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249327872286 : Int)-1) * 1279916492736034812293694902800766480856163333379918371898980461695900221684569153273593735180618673289722115444979182874743342599750111237135138816000000000000000000000 < (4946545984040693904372287534235650092127265104196961545491372748348189296978533402332403624535258843782587637469409077019758592980682508212060047871930536812092632155153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924605549278828432822043400745894706961785388019944042057797424498281230664515052840685692738192136641616527573487807888731771705102125921435195305459821808674016329727 rfl
  have hInt119 : (4946545984040693904372287534235650092127265104196961545491372748348189296978533402332403624535258843782587637469409077019758592980682508212060047871930536812092632155153 : Int) * 1099511627776 ≤ (4249327872286 : Int) * 1279916492736034812293694902800766480856163333379918371898980461695900221684569153273593735180618673289722115444979182874743342599750111237135138816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355310943457206379471651502054871773894377945359974329841183037197618991020054100432908042442426536648105587871491374986011570894647985315699943510540178191325983670272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) + ((q11EdgeS000G020082F04LogUp - q11EdgeS000G020082F04LogDown) / q11EdgeS000G020082F04LogDown)) + ((q11EdgeS000G020082F04LogK : Rat) * L2.hi))) = N3.frac (4249327872286) 1099511627776 := root129_rup_cert (4249327872286 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082F04LogPositive.lo = N3.frac (2124663936111) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G020082F04LogPositive.hi = N3.frac (2124663936143) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249327872222 : Int) * 549755813888 = (2124663936111 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) + ((q11EdgeS000G020082F04LogK : Rat) * L2.lo))) = q11EdgeS000G020082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249327872286 : Int) * 549755813888 = (2124663936143 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082F04LogY * q11EdgeS000G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F04LogY) * q11EdgeS000G020082F04LogP6) / ((1 : Rat) - (q11EdgeS000G020082F04LogY ^ 2))))) + ((q11EdgeS000G020082F04LogUp - q11EdgeS000G020082F04LogDown) / q11EdgeS000G020082F04LogDown)) + ((q11EdgeS000G020082F04LogK : Rat) * L2.hi))) = q11EdgeS000G020082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082F04LogValue : QI := ⟨((2124663936111 : Rat) / 549755813888), ((2124663936143 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082F04LogValue_exact : logI q11EdgeS000G020082F04LogArgument = q11EdgeS000G020082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082F04LogArgument q11EdgeS000G020082F04LogK q11EdgeS000G020082F04LogPositive q11EdgeS000G020082F04LogValue q11EdgeS000G020082F04LogK_exact q11EdgeS000G020082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F04LogArgument = N3.frac (1192862876800131543542611839456993666507480601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (1192862876800131543542611839456993666507480601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192862876800131543542611839456993666507480600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F04LogPositive.lo = N3.frac (2124663936111) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G020082F04LogPositive.hi = N3.frac (2124663936143) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G020082F04LogValue.lo = N3.frac (2124663936111) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G020082F04LogValue.hi = N3.frac (2124663936143) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124663936111 : Int) * 549755813888 = (2124663936111 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G020082F04LogPositive.lo = q11EdgeS000G020082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124663936143 : Int) * 549755813888 = (2124663936143 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G020082F04LogPositive.hi = q11EdgeS000G020082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082F04AtanMagnitude : Rat := ((34537377723285196210949 : Rat) / 180046658550000000000)
def q11EdgeS000G020082F04AtanReduced : Rat := ((180046658550000000000 : Rat) / 34537377723285196210949)
def q11EdgeS000G020082F04AtanRatio : Rat := ((180046658550000000000 : Rat) / 34537377723285196210949)
def q11EdgeS000G020082F04AtanDown : Rat := ((2865929721 : Rat) / 549755813888)
def q11EdgeS000G020082F04AtanUp : Rat := ((5731859443 : Rat) / 1099511627776)
def q11EdgeS000G020082F04AtanIndex : Nat := 0
theorem q11EdgeS000G020082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082F04AtanArgument = q11EdgeS000G020082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082F04AtanArgument = N3.frac (34537377723285196210949) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (34537377723285196210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34537377723285196210949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082F04AtanMagnitude = N3.frac (34537377723285196210949) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34537377723285196210949 : Int) * 180046658550000000000 = (34537377723285196210949 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082F04AtanArgument = q11EdgeS000G020082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082F04AtanMagnitude = q11EdgeS000G020082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G020082F04AtanMagnitude = N3.frac (34537377723285196210949) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (34537377723285196210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34357331064735196210948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (34537377723285196210949 : Int) = (180046658550000000000 : Int) * 1 * (34537377723285196210949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082F04AtanMagnitude) = N3.frac (180046658550000000000) (34537377723285196210949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082F04AtanReduced = N3.frac (180046658550000000000) (34537377723285196210949) := rfl
  have hInt14 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 34537377723285196210949 = (180046658550000000000 : Int) * 34537377723285196210949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082F04AtanMagnitude) = q11EdgeS000G020082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082F04AtanIndex_exact : atIdx q11EdgeS000G020082F04AtanReduced = q11EdgeS000G020082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G020082F04AtanReduced = N3.frac (180046658550000000000) (34537377723285196210949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34537377723285196210949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34537377723285196210948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 34537377723285196210949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33097004454885196210948 rfl
  have hBridge13 : q11EdgeS000G020082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082F04AtanIndex]
theorem q11EdgeS000G020082F04AtanRatio_exact : (q11EdgeS000G020082F04AtanReduced - (q11EdgeS000G020082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082F04AtanReduced * ((q11EdgeS000G020082F04AtanIndex : Rat) / 4)) = q11EdgeS000G020082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G020082F04AtanReduced = N3.frac (180046658550000000000) (34537377723285196210949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 34537377723285196210949) * (34537377723285196210949 : Int) = (180046658550000000000 : Int) * 34537377723285196210949 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082F04AtanReduced - ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (34537377723285196210949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34537377723285196210949 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082F04AtanReduced * ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082F04AtanReduced * ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (34537377723285196210949 : Int) = (180046658550000000000 : Int) * 34537377723285196210949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F04AtanReduced - ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F04AtanReduced * ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (34537377723285196210949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082F04AtanRatio = N3.frac (180046658550000000000) (34537377723285196210949) := rfl
  have hInt35 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34537377723285196210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 34537377723285196210949 = (180046658550000000000 : Int) * 34537377723285196210949 := rfl
  have hBridge38 : ((q11EdgeS000G020082F04AtanReduced - ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F04AtanReduced * ((q11EdgeS000G020082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082F04AtanDown_exact : rdn q11EdgeS000G020082F04AtanRatio = q11EdgeS000G020082F04AtanDown := by
  have hBridge1 : q11EdgeS000G020082F04AtanRatio = N3.frac (180046658550000000000) (34537377723285196210949) := rfl
  have hInt2 : 0 < (34537377723285196210949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5731859442 : Int) * 34537377723285196210949 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12807452724249350569542 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((5731859442 : Int)+1) * 34537377723285196210949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21729924999035845641406 rfl
  have hBridge5 : (rdn q11EdgeS000G020082F04AtanRatio) = N3.frac (5731859442) 1099511627776 := root129_rdn_cert (5731859442 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5731859442 : Int) * 549755813888 = (2865929721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082F04AtanRatio) = q11EdgeS000G020082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082F04AtanUp_exact : rup q11EdgeS000G020082F04AtanRatio = q11EdgeS000G020082F04AtanUp := by
  have hBridge1 : q11EdgeS000G020082F04AtanRatio = N3.frac (180046658550000000000) (34537377723285196210949) := rfl
  have hInt2 : 0 < (34537377723285196210949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5731859443 : Int)-1) * 34537377723285196210949 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12807452724249350569541 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (5731859443 : Int) * 34537377723285196210949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21729924999035845641407 rfl
  have hBridge5 : (rup q11EdgeS000G020082F04AtanRatio) = N3.frac (5731859443) 1099511627776 := root129_rup_cert (5731859443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F04AtanUp = N3.frac (5731859443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5731859443 : Int) * 1099511627776 = (5731859443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082F04AtanRatio) = q11EdgeS000G020082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082F04AtanH0 : Rat := ((970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G020082F04AtanH1 : Rat := ((3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G020082F04AtanH2 : Rat := ((2125696611516369705332946437618850569717702793139058737734712034824679213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G020082F04AtanH3 : Rat := ((1004761137876401111158262683944633541966341654951 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G020082F04AtanH4 : Rat := ((3324472081961738830201415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G020082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F04AtanP1 : Rat := ((8213553165711137841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G020082F04AtanP2 : Rat := ((67462455605963454154899350558902141281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G020082F04AtanP3 : Rat := ((554106465809008226776489158552132805172594516445847314321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G020082F04AtanP4 : Rat := ((4551182916386589882330628704555128109198362470831146256441738228486884320961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G020082F04AtanP5 : Rat := ((37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G020082F04AtanP6 : Rat := ((307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G020082F04AtanH6_exact : hsum (-q11EdgeS000G020082F04AtanDown ^ 2) 6 0 = q11EdgeS000G020082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge8 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (-8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082F04AtanH5_exact : hsum (-q11EdgeS000G020082F04AtanDown ^ 2) 5 1 = q11EdgeS000G020082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge8 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (-8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8213553165711137841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH6)) = q11EdgeS000G020082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F04AtanDown ^ 2) 5 0 q11EdgeS000G020082F04AtanH6 q11EdgeS000G020082F04AtanH5 q11EdgeS000G020082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aa7f5bbd484bfda1 : q11EdgeS000G020082F04AtanH4 = N3.frac (3324472081961738830201415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanH4_exact : hsum (-q11EdgeS000G020082F04AtanDown ^ 2) 4 2 = q11EdgeS000G020082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge8 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (-8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F04AtanH4 = N3.frac (3324472081961738830201415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa7f5bbd484bfda1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8213553165711137841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-8213553165711137841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH5) = N3.frac (-8213553165711137841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-8213553165711137841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324472081961738830201415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH5)) = N3.frac (3324472081961738830201415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324472081961738830201415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324472081961738830201415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH5)) = q11EdgeS000G020082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F04AtanDown ^ 2) 4 1 q11EdgeS000G020082F04AtanH5 q11EdgeS000G020082F04AtanH4 q11EdgeS000G020082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac6eb0ea6000a674 : q11EdgeS000G020082F04AtanH3 = N3.frac (1004761137876401111158262683944633541966341654951) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanH3_exact : hsum (-q11EdgeS000G020082F04AtanDown ^ 2) 3 3 = q11EdgeS000G020082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge8 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (-8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F04AtanH3 = N3.frac (1004761137876401111158262683944633541966341654951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac6eb0ea6000a674
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F04AtanH4 = N3.frac (3324472081961738830201415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa7f5bbd484bfda1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8213553165711137841 : Int) * (3324472081961738830201415 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-3033969799235015252948363973004863873138335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH4) = N3.frac (-3033969799235015252948363973004863873138335) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-3033969799235015252948363973004863873138335 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004761137876401111158262683944633541966341654951 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH4)) = N3.frac (1004761137876401111158262683944633541966341654951) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004761137876401111158262683944633541966341654951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004761137876401111158262683944633541966341654951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH4)) = q11EdgeS000G020082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F04AtanDown ^ 2) 3 2 q11EdgeS000G020082F04AtanH4 q11EdgeS000G020082F04AtanH3 q11EdgeS000G020082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dbf8358b16ba830b : q11EdgeS000G020082F04AtanH2 = N3.frac (2125696611516369705332946437618850569717702793139058737734712034824679213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanH2_exact : hsum (-q11EdgeS000G020082F04AtanDown ^ 2) 2 4 = q11EdgeS000G020082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge8 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (-8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F04AtanH2 = N3.frac (2125696611516369705332946437618850569717702793139058737734712034824679213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbf8358b16ba830b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F04AtanH3 = N3.frac (1004761137876401111158262683944633541966341654951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac6eb0ea6000a674
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8213553165711137841 : Int) * (1004761137876401111158262683944633541966341654951 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-8252659024788239391673592494653927447754057884064251069085221100791 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH3) = N3.frac (-8252659024788239391673592494653927447754057884064251069085221100791) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-8252659024788239391673592494653927447754057884064251069085221100791 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125696611516369705332946437618850569717702793139058737734712034824679213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH3)) = N3.frac (2125696611516369705332946437618850569717702793139058737734712034824679213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125696611516369705332946437618850569717702793139058737734712034824679213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125696611516369705332946437618850569717702793139058737734712034824679213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH3)) = q11EdgeS000G020082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F04AtanDown ^ 2) 2 3 q11EdgeS000G020082F04AtanH3 q11EdgeS000G020082F04AtanH2 q11EdgeS000G020082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a524ae4ccdb21d92 : q11EdgeS000G020082F04AtanH1 = N3.frac (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanH1_exact : hsum (-q11EdgeS000G020082F04AtanDown ^ 2) 1 5 = q11EdgeS000G020082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge8 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (-8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F04AtanH1 = N3.frac (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a524ae4ccdb21d92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F04AtanH2 = N3.frac (2125696611516369705332946437618850569717702793139058737734712034824679213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbf8358b16ba830b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8213553165711137841 : Int) * (2125696611516369705332946437618850569717702793139058737734712034824679213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-17459522132861717141482306479888062876383801508167323324234428807522682517247798334050399133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH2) = N3.frac (-17459522132861717141482306479888062876383801508167323324234428807522682517247798334050399133) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-17459522132861717141482306479888062876383801508167323324234428807522682517247798334050399133 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH2)) = N3.frac (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH2)) = q11EdgeS000G020082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F04AtanDown ^ 2) 1 4 q11EdgeS000G020082F04AtanH2 q11EdgeS000G020082F04AtanH1 q11EdgeS000G020082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1e74cb97a8f293e : q11EdgeS000G020082F04AtanH0 = N3.frac (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanH0_exact : hsum (-q11EdgeS000G020082F04AtanDown ^ 2) 0 6 = q11EdgeS000G020082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge8 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (-8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F04AtanH0 = N3.frac (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1e74cb97a8f293e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F04AtanH1 = N3.frac (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a524ae4ccdb21d92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8213553165711137841 : Int) * (3212271874674032593450463665874613320663094446670910327833195339727462566427239708787968174859561 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-8794721941784583945636309410277308734960845728237990969930056660907217047307508903408826882211321698902301229249267 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH1) = N3.frac (-8794721941784583945636309410277308734960845728237990969930056660907217047307508903408826882211321698902301229249267) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-8794721941784583945636309410277308734960845728237990969930056660907217047307508903408826882211321698902301229249267 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH1)) = N3.frac (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F04AtanDown ^ 2)) * q11EdgeS000G020082F04AtanH1)) = q11EdgeS000G020082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F04AtanDown ^ 2) 0 5 q11EdgeS000G020082F04AtanH1 q11EdgeS000G020082F04AtanH0 q11EdgeS000G020082F04AtanH1_exact hBridge33
theorem q11EdgeS000G020082F04AtanP0_exact : (q11EdgeS000G020082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1269b49865e89794 : q11EdgeS000G020082F04AtanP1 = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanP1_exact : (q11EdgeS000G020082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G020082F04AtanP1 = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1269b49865e89794
  have hBridge2 : q11EdgeS000G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge10 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8213553165711137841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04AtanP0 * (q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8213553165711137841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (8213553165711137841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F04AtanP0 * (q11EdgeS000G020082F04AtanDown ^ 2)) = q11EdgeS000G020082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04AtanDown ^ 2) 0 q11EdgeS000G020082F04AtanP0 q11EdgeS000G020082F04AtanP1 q11EdgeS000G020082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bdac725d44025e64 : q11EdgeS000G020082F04AtanP2 = N3.frac (67462455605963454154899350558902141281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanP2_exact : (q11EdgeS000G020082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G020082F04AtanP2 = N3.frac (67462455605963454154899350558902141281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bdac725d44025e64
  have hBridge2 : q11EdgeS000G020082F04AtanP1 = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1269b49865e89794
  have hBridge3 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge10 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8213553165711137841 : Int) * (8213553165711137841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (67462455605963454154899350558902141281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04AtanP1 * (q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (67462455605963454154899350558902141281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67462455605963454154899350558902141281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (67462455605963454154899350558902141281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F04AtanP1 * (q11EdgeS000G020082F04AtanDown ^ 2)) = q11EdgeS000G020082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04AtanDown ^ 2) 1 q11EdgeS000G020082F04AtanP1 q11EdgeS000G020082F04AtanP2 q11EdgeS000G020082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_090574fa93a50d78 : q11EdgeS000G020082F04AtanP3 = N3.frac (554106465809008226776489158552132805172594516445847314321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanP3_exact : (q11EdgeS000G020082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G020082F04AtanP3 = N3.frac (554106465809008226776489158552132805172594516445847314321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_090574fa93a50d78
  have hBridge2 : q11EdgeS000G020082F04AtanP2 = N3.frac (67462455605963454154899350558902141281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bdac725d44025e64
  have hBridge3 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge10 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67462455605963454154899350558902141281 : Int) * (8213553165711137841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (554106465809008226776489158552132805172594516445847314321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04AtanP2 * (q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (554106465809008226776489158552132805172594516445847314321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (554106465809008226776489158552132805172594516445847314321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (554106465809008226776489158552132805172594516445847314321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F04AtanP2 * (q11EdgeS000G020082F04AtanDown ^ 2)) = q11EdgeS000G020082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04AtanDown ^ 2) 2 q11EdgeS000G020082F04AtanP2 q11EdgeS000G020082F04AtanP3 q11EdgeS000G020082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27a461bc78b9cab4 : q11EdgeS000G020082F04AtanP4 = N3.frac (4551182916386589882330628704555128109198362470831146256441738228486884320961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanP4_exact : (q11EdgeS000G020082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G020082F04AtanP4 = N3.frac (4551182916386589882330628704555128109198362470831146256441738228486884320961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27a461bc78b9cab4
  have hBridge2 : q11EdgeS000G020082F04AtanP3 = N3.frac (554106465809008226776489158552132805172594516445847314321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_090574fa93a50d78
  have hBridge3 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge10 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (554106465809008226776489158552132805172594516445847314321 : Int) * (8213553165711137841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4551182916386589882330628704555128109198362470831146256441738228486884320961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04AtanP3 * (q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (4551182916386589882330628704555128109198362470831146256441738228486884320961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4551182916386589882330628704555128109198362470831146256441738228486884320961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4551182916386589882330628704555128109198362470831146256441738228486884320961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F04AtanP3 * (q11EdgeS000G020082F04AtanDown ^ 2)) = q11EdgeS000G020082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04AtanDown ^ 2) 3 q11EdgeS000G020082F04AtanP3 q11EdgeS000G020082F04AtanP4 q11EdgeS000G020082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_73a22e7830f092d2 : q11EdgeS000G020082F04AtanP5 = N3.frac (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanP5_exact : (q11EdgeS000G020082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G020082F04AtanP5 = N3.frac (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73a22e7830f092d2
  have hBridge2 : q11EdgeS000G020082F04AtanP4 = N3.frac (4551182916386589882330628704555128109198362470831146256441738228486884320961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27a461bc78b9cab4
  have hBridge3 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge10 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4551182916386589882330628704555128109198362470831146256441738228486884320961 : Int) * (8213553165711137841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04AtanP4 * (q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F04AtanP4 * (q11EdgeS000G020082F04AtanDown ^ 2)) = q11EdgeS000G020082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04AtanDown ^ 2) 4 q11EdgeS000G020082F04AtanP4 q11EdgeS000G020082F04AtanP5 q11EdgeS000G020082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e439f6144203cd9 : q11EdgeS000G020082F04AtanP6 = N3.frac (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanP6_exact : (q11EdgeS000G020082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G020082F04AtanP6 = N3.frac (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e439f6144203cd9
  have hBridge2 : q11EdgeS000G020082F04AtanP5 = N3.frac (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73a22e7830f092d2
  have hBridge3 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2865929721 : Int) * (2865929721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8213553165711137841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F04AtanDown ^ 2) = (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanDown) := pow_two q11EdgeS000G020082F04AtanDown
  have hBridge10 : (q11EdgeS000G020082F04AtanDown ^ 2) = N3.frac (8213553165711137841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37381382850617524084728956023011669743416636354166117243417227489051151941511425004389956585201 : Int) * (8213553165711137841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F04AtanP5 * (q11EdgeS000G020082F04AtanDown ^ 2)) = N3.frac (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F04AtanP5 * (q11EdgeS000G020082F04AtanDown ^ 2)) = q11EdgeS000G020082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F04AtanDown ^ 2) 5 q11EdgeS000G020082F04AtanP5 q11EdgeS000G020082F04AtanP6 q11EdgeS000G020082F04AtanP5_exact hBridge19
def q11EdgeS000G020082F04AtanSeries : QI := ⟨((10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Rat) / (5005 * 2 ^ 507)), ((10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G020082F04AtanShifted : QI := ⟨((10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Rat) / (5005 * 2 ^ 507)), ((10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G020082F04AtanPositive : QI := ⟨((62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G020082F04AtanValue : QI := ⟨((860688509329 : Rat) / 549755813888), ((430344254665 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_368cb21edcbbd49f : q11EdgeS000G020082F04AtanSeries.lo = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78da08c524fd5dd8 : q11EdgeS000G020082F04AtanSeries.hi = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanSeries_exact : atser q11EdgeS000G020082F04AtanRatio = q11EdgeS000G020082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082F04AtanRatio q11EdgeS000G020082F04AtanDown q11EdgeS000G020082F04AtanUp q11EdgeS000G020082F04AtanH0 q11EdgeS000G020082F04AtanP6 q11EdgeS000G020082F04AtanSeries
    q11EdgeS000G020082F04AtanDown_exact q11EdgeS000G020082F04AtanUp_exact q11EdgeS000G020082F04AtanH0_exact q11EdgeS000G020082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F04AtanDown = N3.frac (2865929721) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082F04AtanUp = N3.frac (5731859443) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082F04AtanH0 = N3.frac (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1e74cb97a8f293e
  have hBridge7 : q11EdgeS000G020082F04AtanP6 = N3.frac (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e439f6144203cd9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2865929721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2865929721 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2865929721 : Int) * (970856637957218183206609911758128366848429814778540367907276019423953677232643961956344111693482110067776411379930696973 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (2782406893551728317733446429760807449884106108356343873383736916217682142908275361981879894205694021225033741756466007375165434533 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanH0) = N3.frac (2782406893551728317733446429760807449884106108356343873383736916217682142908275361981879894205694021225033741756466007375165434533) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2865929721 : Int) * (307033975451349603044571816504332963709362916579553503960814448230057690494866747058716659859045554959248571691041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (879937795602807216926990456638726165974677588600586047910989346548738180733857808330165407607886326650649425436153631329561 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanP6) = N3.frac (879937795602807216926990456638726165974677588600586047910989346548738180733857808330165407607886326650649425436153631329561) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (879937795602807216926990456638726165974677588600586047910989346548738180733857808330165407607886326650649425436153631329561 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (879937795602807216926990456638726165974677588600586047910989346548738180733857808330165407607886326650649425436153631329561 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanP6) / (13 : Rat)) = N3.frac (879937795602807216926990456638726165974677588600586047910989346548738180733857808330165407607886326650649425436153631329561) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2782406893551728317733446429760807449884106108356343873383736916217682142908275361981879894205694021225033741756466007375165434533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (879937795602807216926990456638726165974677588600586047910989346548738180733857808330165407607886326650649425436153631329561 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanH0) - ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanP6) / (13 : Rat))) = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2782406893551728317733446429760807449884106108356343873383736916217682142908275361981879894205694021225033741756466007375165434533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (879937795602807216926990456638726165974677588600586047910989346548738180733857808330165407607886326650649425436153631329561 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10932101486437356641201086020060743783130347373985345657197636650367470079207825274266397877235654535758136114994580421431177630065960657940403645887902361 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanH0) + ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanP6) / (13 : Rat))) = N3.frac (10932101486437356641201086020060743783130347373985345657197636650367470079207825274266397877235654535758136114994580421431177630065960657940403645887902361) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5731859443 : Int) * 549755813888 - (2865929721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G020082F04AtanUp - q11EdgeS000G020082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((10932101486437356641201086020060743783130347373985345657197636650367470079207825274266397877235654535758136114994580421431177630065960657940403645887902361 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanH0) + ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F04AtanUp - q11EdgeS000G020082F04AtanDown)) = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082F04AtanSeries.lo = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_368cb21edcbbd49f
  have hBridge52 : q11EdgeS000G020082F04AtanSeries.hi = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78da08c524fd5dd8
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanH0) - ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanP6) / (13 : Rat))) = q11EdgeS000G020082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanH0) + ((q11EdgeS000G020082F04AtanDown * q11EdgeS000G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F04AtanUp - q11EdgeS000G020082F04AtanDown)) = q11EdgeS000G020082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ecf371c69ea0068b : q11EdgeS000G020082F04AtanShifted.lo = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86c68f258c811f93 : q11EdgeS000G020082F04AtanShifted.hi = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanShifted_exact : atanS q11EdgeS000G020082F04AtanReduced = q11EdgeS000G020082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082F04AtanReduced q11EdgeS000G020082F04AtanRatio q11EdgeS000G020082F04AtanIndex q11EdgeS000G020082F04AtanSeries q11EdgeS000G020082F04AtanShifted
    q11EdgeS000G020082F04AtanIndex_exact q11EdgeS000G020082F04AtanRatio_exact q11EdgeS000G020082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F04AtanSeries.lo = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_368cb21edcbbd49f
  have hBridge5 : q11EdgeS000G020082F04AtanSeries.hi = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78da08c524fd5dd8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082F04AtanSeries.lo) = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082F04AtanSeries.hi) = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082F04AtanShifted.lo = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecf371c69ea0068b
  have hBridge17 : q11EdgeS000G020082F04AtanShifted.hi = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86c68f258c811f93
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082F04AtanSeries.lo) = q11EdgeS000G020082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082F04AtanSeries.hi) = q11EdgeS000G020082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b1c49559460234eb : q11EdgeS000G020082F04AtanPositive.lo = N3.frac (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66b86475dee4d40f : q11EdgeS000G020082F04AtanPositive.hi = N3.frac (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F04AtanPositive_exact : atanP q11EdgeS000G020082F04AtanMagnitude = q11EdgeS000G020082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082F04AtanMagnitude q11EdgeS000G020082F04AtanReduced q11EdgeS000G020082F04AtanShifted q11EdgeS000G020082F04AtanPositive
    q11EdgeS000G020082F04AtanReduced_exact q11EdgeS000G020082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F04AtanMagnitude = N3.frac (34537377723285196210949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (34537377723285196210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34357331064735196210948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082F04AtanShifted.lo = N3.frac (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecf371c69ea0068b
  have hBridge24 : q11EdgeS000G020082F04AtanShifted.hi = N3.frac (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86c68f258c811f93
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (10932101488344626110723979222949524805483227911127891275366359869367724056615660424753815715211989014009207564659489331375347569957527688979812565316367001 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F04AtanShifted.hi) = N3.frac (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (10932101486437356641201086019383191680516185816951563005585817502566968335985374017374936080393126136593065602580353057573105158544960600354565349764140391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F04AtanShifted.lo) = N3.frac (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082F04AtanPositive.lo = N3.frac (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1c49559460234eb
  have hBridge46 : q11EdgeS000G020082F04AtanPositive.hi = N3.frac (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66b86475dee4d40f
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F04AtanShifted.hi) = q11EdgeS000G020082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F04AtanShifted.lo) = q11EdgeS000G020082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082F04AtanValue_exact : atanI q11EdgeS000G020082F04AtanArgument = q11EdgeS000G020082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082F04AtanArgument q11EdgeS000G020082F04AtanMagnitude q11EdgeS000G020082F04AtanPositive q11EdgeS000G020082F04AtanValue
    q11EdgeS000G020082F04AtanMagnitude_exact q11EdgeS000G020082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F04AtanArgument = N3.frac (34537377723285196210949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (34537377723285196210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34537377723285196210949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F04AtanPositive.lo = N3.frac (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1c49559460234eb
  have hBridge10 : q11EdgeS000G020082F04AtanPositive.hi = N3.frac (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66b86475dee4d40f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721377018658 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27138493633453769070809367163566742678173295022142280848873569364742312741171559437541095184254996625592013160510426346274024859987799312364522501945011749133473697234944 rfl
  have hInt13 : (62620731987496131124218588999983817845705509081168100510953403344295587414311042725279556426194398474750229452335180826955827644472841332584539021480941402635914902702219 : Int) * 1099511627776 < ((1721377018658 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12859846192034976191436761822327138564122343260195461512854636927545650273978333499936362853076913302484617342561932431560770962795785629607912265107788250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G020082F04AtanPositive.lo) = N3.frac (1721377018658) 1099511627776 := root129_rdn_cert (1721377018658 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721377018660 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27138493853346967734322355024881930450913596111647129877545106556490267248727307589853835019503086587764942911240025790718022832295450375896842665643783023354471207927807 rfl
  have hInt17 : (62620731987532509402569575823996178509367337910572063483101552647134597669253043406539940326101745513240872624061740894513886624232247756307415988562392946463513892943733 : Int) * 1099511627776 ≤ (1721377018660 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12859845972141777527923773961011950791382042170690612484183099735797695766422585347623623017828823340311687591832332987116772990488134566075592101409016976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G020082F04AtanPositive.hi) = N3.frac (1721377018660) 1099511627776 := root129_rup_cert (1721377018660 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082F04AtanValue.lo = N3.frac (860688509329) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G020082F04AtanValue.hi = N3.frac (430344254665) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721377018658 : Int) * 549755813888 = (860688509329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082F04AtanPositive.lo) = q11EdgeS000G020082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721377018660 : Int) * 274877906944 = (430344254665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082F04AtanPositive.hi) = q11EdgeS000G020082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082F04 : EV := ⟨⟨((3570717161431 : Rat) / 549755813888), ((1785358580771 : Rat) / 274877906944)⟩, ⟨((2124663936111 : Rat) / 1099511627776), ((2124663936143 : Rat) / 1099511627776)⟩, ⟨((860688509329 : Rat) / 549755813888), ((430344254665 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G020082F04AtU_exact : edge q11EdgeS000G020082F04U q11EdgeS000G020082Y = q11EdgeS000G020082F04 := by
  refine q11Edge082_exact q11EdgeS000G020082F04U q11EdgeS000G020082Y q11EdgeS000G020082F04LogArgument q11EdgeS000G020082F04AtanArgument q11EdgeS000G020082F04LogValue q11EdgeS000G020082F04AtanValue q11EdgeS000G020082F04
    q11EdgeS000G020082F04LogArgument_exact q11EdgeS000G020082F04AtanArgument_exact q11EdgeS000G020082F04LogValue_exact q11EdgeS000G020082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F04U = N3.frac (34537377723285196210949) (5001236315068554005000) := rfl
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
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (34537377723285196210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34537377723285196210949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082F04LogValue.lo = N3.frac (2124663936111) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G020082F04LogValue.hi = N3.frac (2124663936143) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124663936111 : Int) * (1099511627776 : Int) = (2124663936111 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.lo) = N3.frac (2124663936111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124663936143 : Int) * (1099511627776 : Int) = (2124663936143 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.hi) = N3.frac (2124663936143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082F04AtanValue.lo = N3.frac (860688509329) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G020082F04AtanValue.hi = N3.frac (430344254665) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124663936111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025152308335 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025152308335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34537377723285196210949 : Int) * (1025152308335 : Int) * (1099783496334693962213622808576000 : Int) = (7081214499372725155037552590191983 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.lo) - (1 : Rat))) = N3.frac (7081214499372725155037552590191983) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (860688509329 : Int) * (4296029282557398289896964096 : Int) = (242131390870417113457734375 : Int) * 1000247263013710801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.lo) = N3.frac (242131390870417113457734375) (4296029282557398289896964096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7081214499372725155037552590191983 : Int) * 4296029282557398289896964096 + (242131390870417113457734375 : Int) * 1099783496334693962213622808576000) * (1099783496334693962213622808576000 : Int) = (7143200135435551936082732590191983 : Int) * 1099783496334693962213622808576000 * 4296029282557398289896964096 := rfl
  have hBridge57 : ((q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.lo)) = N3.frac (7143200135435551936082732590191983) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124663936143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025152308367 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025152308367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34537377723285196210949 : Int) * (1025152308367 : Int) * (5498917481673469811068114042880000 : Int) = (35406072497968821862332889229710283 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.hi) - (1 : Rat))) = N3.frac (35406072497968821862332889229710283) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148014641278699144948482048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (430344254665 : Int) * (2148014641278699144948482048 : Int) = (121065695435349218180859375 : Int) * 1000247263013710801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.hi) = N3.frac (121065695435349218180859375) (2148014641278699144948482048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148014641278699144948482048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35406072497968821862332889229710283 : Int) * 2148014641278699144948482048 + (121065695435349218180859375 : Int) * 5498917481673469811068114042880000) * (5498917481673469811068114042880000 : Int) = (35716000678283315860875889229710283 : Int) * 5498917481673469811068114042880000 * 2148014641278699144948482048 := rfl
  have hBridge77 : ((q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.hi)) = N3.frac (35716000678283315860875889229710283) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099783496334693962213622808576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7141434322862 : Int) * 1099783496334693962213622808576000 ≤ (7143200135435551936082732590191983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729333024270402693286754210807808 rfl
  have hInt80 : (7143200135435551936082732590191983 : Int) * 1099511627776 < ((7141434322862 : Int)+1) * 1099783496334693962213622808576000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370450472064291268926868597768191 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.lo))) = N3.frac (7141434322862) 1099511627776 := root129_rdn_cert (7141434322862 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498917481673469811068114042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7141434323084 : Int)-1) * 5498917481673469811068114042880000 < (35716000678283315860875889229710283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3957777249354809050040806416580607 rfl
  have hInt84 : (35716000678283315860875889229710283 : Int) * 1099511627776 ≤ (7141434323084 : Int) * 5498917481673469811068114042880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1541140232318660761027307626299392 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.hi))) = N3.frac (7141434323084) 1099511627776 := root129_rup_cert (7141434323084 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082F04.g.lo = N3.frac (3570717161431) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7141434322862 : Int) * 549755813888 = (3570717161431 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.lo))) = q11EdgeS000G020082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082F04.g.hi = N3.frac (1785358580771) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7141434323084 : Int) * 274877906944 = (1785358580771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F04AtanValue.hi))) = q11EdgeS000G020082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082F04.l.lo = N3.frac (2124663936111) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124663936111 : Int) * 1099511627776 = (2124663936111 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.lo) = q11EdgeS000G020082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082F04.l.hi = N3.frac (2124663936143) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124663936143 : Int) * 1099511627776 = (2124663936143 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F04LogValue.hi) = q11EdgeS000G020082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082F04.a.lo = N3.frac (860688509329) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860688509329 : Int) * 549755813888 = (860688509329 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G020082F04AtanValue.lo = q11EdgeS000G020082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082F04.a.hi = N3.frac (430344254665) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430344254665 : Int) * 274877906944 = (430344254665 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G020082F04AtanValue.hi = q11EdgeS000G020082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082F04_exact : edge (q11EdgeS000G020082X + frequencyEdge 4) q11EdgeS000G020082Y = q11EdgeS000G020082F04 := by
  rw [q11EdgeS000G020082F04U_exact]
  exact q11EdgeS000G020082F04AtU_exact

end Li2Lean.P0.Q11Data
end
