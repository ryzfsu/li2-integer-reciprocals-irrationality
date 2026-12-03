/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G028.Coordinates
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
def q11EdgeS003G028082F02U : Rat := ((995949936307608279941 : Rat) / 206243057412379045000)
def q11EdgeS003G028082F02LogArgument : Rat := ((998464119106380379512140921440260622963481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082F02AtanArgument : Rat := ((995949936307608279941 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082F02U_exact : q11EdgeS003G028082X + frequencyEdge 2 = q11EdgeS003G028082F02U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 2 + (5 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (995949936307608279941 : Int) * 206243057412379045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G028082X + frequencyEdge 2) = N3.frac (995949936307608279941) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082F02U = N3.frac (995949936307608279941) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (995949936307608279941 : Int) * 206243057412379045000 = (995949936307608279941 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X + frequencyEdge 2) = q11EdgeS003G028082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082F02LogArgument_exact : q11EdgeS003G028082F02U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082F02LogArgument := by
  have hBridge1 : q11EdgeS003G028082F02U = N3.frac (995949936307608279941) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995949936307608279941 : Int) * (995949936307608279941 : Int) * (42536198730805878937137606755112025000000 : Int) = (991916275631128989535240921440260622963481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082F02U * q11EdgeS003G028082F02U) = N3.frac (991916275631128989535240921440260622963481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02U ^ 2) = (q11EdgeS003G028082F02U * q11EdgeS003G028082F02U) := pow_two q11EdgeS003G028082F02U
  have hBridge8 : (q11EdgeS003G028082F02U ^ 2) = N3.frac (991916275631128989535240921440260622963481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((991916275631128989535240921440260622963481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (998464119106380379512140921440260622963481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082F02U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (998464119106380379512140921440260622963481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082F02LogArgument = N3.frac (998464119106380379512140921440260622963481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (998464119106380379512140921440260622963481 : Int) * 42536198730805878937137606755112025000000 = (998464119106380379512140921440260622963481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082F02U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082F02AtanArgument_exact : q11EdgeS003G028082F02U / q11EdgeS003G028082Y = q11EdgeS003G028082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G028082F02U = N3.frac (995949936307608279941) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (995949936307608279941 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (995949936307608279941 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082F02U / q11EdgeS003G028082Y) = N3.frac (995949936307608279941) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082F02AtanArgument = N3.frac (995949936307608279941) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995949936307608279941 : Int) * 80918746130000000000 = (995949936307608279941 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082F02U / q11EdgeS003G028082Y) = q11EdgeS003G028082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082F02LogK : Int := 5
def q11EdgeS003G028082F02LogDown : Rat := ((403267886247 : Rat) / 549755813888)
def q11EdgeS003G028082F02LogUp : Rat := ((806535772495 : Rat) / 1099511627776)
def q11EdgeS003G028082F02LogY : Rat := ((-146487927641 : Rat) / 953023700135)
theorem q11EdgeS003G028082F02LogK_exact : logRed q11EdgeS003G028082F02LogArgument = q11EdgeS003G028082F02LogK := by
  have hBridge1 : q11EdgeS003G028082F02LogArgument = N3.frac (998464119106380379512140921440260622963481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12412162399324398826927107468104509914921 : Int) * 998464119106380379512140921440260622963481 + (-291354168121077339841618649950793303920088 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082F02LogArgument.num = (998464119106380379512140921440260622963481 : Int) ∧ q11EdgeS003G028082F02LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (12412162399324398826927107468104509914921) (-291354168121077339841618649950793303920088) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 998464119106380379512140921440260622963481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (998464119106380379512140921440260622963481 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 998464119106380379512140921440260622963481 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1361158359385788125988403416163584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (998464119106380379512140921440260622963481 : Int) * 1 * (1361158359385788125988403416163584800000000 : Int) = (998464119106380379512140921440260622963481 : Int) * 42536198730805878937137606755112025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082F02LogArgument / pow2z (5 : Int)) = N3.frac (998464119106380379512140921440260622963481) (1361158359385788125988403416163584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1361158359385788125988403416163584800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361158359385788125988403416163584799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (998464119106380379512140921440260622963481 : Int) * 3 ≤ (4 : Int) * 1361158359385788125988403416163584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2449241080224011365417190900333557331109557 rfl
  have hBridge42 : (q11EdgeS003G028082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1361158359385788125988403416163584800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361158359385788125988403416163584799999999 rfl
  have hInt45 : (2 : Int) * 1361158359385788125988403416163584800000000 ≤ (998464119106380379512140921440260622963481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273075638547564886559615931993612268890443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G028082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 998464119106380379512140921440260622963481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G028082F02LogDown_exact : rdn (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK) = q11EdgeS003G028082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogArgument = N3.frac (998464119106380379512140921440260622963481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1361158359385788125988403416163584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (998464119106380379512140921440260622963481 : Int) * 1 * (1361158359385788125988403416163584800000000 : Int) = (998464119106380379512140921440260622963481 : Int) * 42536198730805878937137606755112025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK) = N3.frac (998464119106380379512140921440260622963481) (1361158359385788125988403416163584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1361158359385788125988403416163584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (806535772494 : Int) * 1361158359385788125988403416163584800000000 ≤ (998464119106380379512140921440260622963481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703932025753158746276063355976308113248256 rfl
  have hInt18 : (998464119106380379512140921440260622963481 : Int) * 1099511627776 < ((806535772494 : Int)+1) * 1361158359385788125988403416163584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657226333632629379712340060187276686751743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK)) = N3.frac (806535772494) 1099511627776 := root129_rdn_cert (806535772494 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F02LogDown = N3.frac (403267886247) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (806535772494 : Int) * 549755813888 = (403267886247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK)) = q11EdgeS003G028082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F02LogUp_exact : rup (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK) = q11EdgeS003G028082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogArgument = N3.frac (998464119106380379512140921440260622963481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1361158359385788125988403416163584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (998464119106380379512140921440260622963481 : Int) * 1 * (1361158359385788125988403416163584800000000 : Int) = (998464119106380379512140921440260622963481 : Int) * 42536198730805878937137606755112025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK) = N3.frac (998464119106380379512140921440260622963481) (1361158359385788125988403416163584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1361158359385788125988403416163584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((806535772495 : Int)-1) * 1361158359385788125988403416163584800000000 < (998464119106380379512140921440260622963481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703932025753158746276063355976308113248255 rfl
  have hInt18 : (998464119106380379512140921440260622963481 : Int) * 1099511627776 ≤ (806535772495 : Int) * 1361158359385788125988403416163584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657226333632629379712340060187276686751744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK)) = N3.frac (806535772495) 1099511627776 := root129_rup_cert (806535772495 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F02LogUp = N3.frac (806535772495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (806535772495 : Int) * 1099511627776 = (806535772495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082F02LogArgument / pow2z q11EdgeS003G028082F02LogK)) = q11EdgeS003G028082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F02LogY_exact : logCoordinate q11EdgeS003G028082F02LogDown = q11EdgeS003G028082F02LogY := by
  have hBridge1 : q11EdgeS003G028082F02LogDown = N3.frac (403267886247) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((403267886247 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-146487927641 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082F02LogDown - (1 : Rat)) = N3.frac (-146487927641) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((403267886247 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (953023700135 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082F02LogDown + (1 : Rat)) = N3.frac (953023700135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-146487927641 : Int) * 549755813888 * (953023700135 : Int) = (-146487927641 : Int) * 549755813888 * (953023700135 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082F02LogDown - (1 : Rat)) / (q11EdgeS003G028082F02LogDown + (1 : Rat))) = N3.frac (-146487927641) (953023700135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082F02LogDown = ((q11EdgeS003G028082F02LogDown - (1 : Rat)) / (q11EdgeS003G028082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082F02LogDown = N3.frac (-146487927641) (953023700135) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt23 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-146487927641 : Int) * 953023700135 = (-146487927641 : Int) * 953023700135 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082F02LogDown = q11EdgeS003G028082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082F02LogH0 : Rat := ((39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508 : Rat) / 38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375)
def q11EdgeS003G028082F02LogH1 : Rat := ((14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293 : Rat) / 42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375)
def q11EdgeS003G028082F02LogH2 : Rat := ((9602751967279976347046986870096682246976423842991989272874645334524122528 : Rat) / 47202255923088086792541751535221013145595678479162677134750900898918859375)
def q11EdgeS003G028082F02LogH3 : Rat := ((7563397818019780648826191512416881663936687171213 : Rat) / 51970315496805670320995509193997869007364575489375)
def q11EdgeS003G028082F02LogH4 : Rat := ((925811301791824005056764 : Rat) / 8174287557171057591164025)
def q11EdgeS003G028082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F02LogP1 : Rat := ((21458712944554851824881 : Rat) / 908254173019006399018225)
def q11EdgeS003G028082F02LogP2 : Rat := ((460476361236805959209459732466901775890664161 : Rat) / 824925642806439211444373161809489984243882150625)
def q11EdgeS003G028082F02LogP3 : Rat := ((9881230053533764035451173924985346570558928654692714682861954789841 : Rat) / 749242157509334710992726214844777986438026642526391700551601601570140625)
def q11EdgeS003G028082F02LogP4 : Rat := ((212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921 : Rat) / 680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625)
def q11EdgeS003G028082F02LogP5 : Rat := ((4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401 : Rat) / 618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625)
def q11EdgeS003G028082F02LogP6 : Rat := ((97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281 : Rat) / 561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625)
theorem q11EdgeS003G028082F02LogH6_exact : hsum (q11EdgeS003G028082F02LogY ^ 2) 6 0 = q11EdgeS003G028082F02LogH6 := by
  have hBridge1 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt2 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge6 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge8 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082F02LogH5_exact : hsum (q11EdgeS003G028082F02LogY ^ 2) 5 1 = q11EdgeS003G028082F02LogH5 := by
  have hBridge1 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt2 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge6 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge8 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21458712944554851824881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908254173019006399018225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH6)) = q11EdgeS003G028082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 5 0 q11EdgeS003G028082F02LogH6 q11EdgeS003G028082F02LogH5 q11EdgeS003G028082F02LogH6_exact hBridge32
theorem q11EdgeS003G028082F02LogH4_exact : hsum (q11EdgeS003G028082F02LogY ^ 2) 4 2 = q11EdgeS003G028082F02LogH4 := by
  have hBridge1 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt2 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge6 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge8 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogH4 = N3.frac (925811301791824005056764) (8174287557171057591164025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21458712944554851824881 : Int) * (1 : Int) * (908254173019006399018225 : Int) = (1950792085868622893171 : Int) * 908254173019006399018225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH5) = N3.frac (1950792085868622893171) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8174287557171057591164025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 908254173019006399018225 + (1950792085868622893171 : Int) * 9) * (8174287557171057591164025 : Int) = (925811301791824005056764 : Int) * 9 * 908254173019006399018225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH5)) = N3.frac (925811301791824005056764) (8174287557171057591164025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8174287557171057591164025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8174287557171057591164025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (925811301791824005056764 : Int) * 8174287557171057591164025 = (925811301791824005056764 : Int) * 8174287557171057591164025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH5)) = q11EdgeS003G028082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 4 1 q11EdgeS003G028082F02LogH5 q11EdgeS003G028082F02LogH4 q11EdgeS003G028082F02LogH5_exact hBridge32
theorem q11EdgeS003G028082F02LogH3_exact : hsum (q11EdgeS003G028082F02LogY ^ 2) 3 3 = q11EdgeS003G028082F02LogH3 := by
  have hBridge1 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt2 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge6 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge8 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogH3 = N3.frac (7563397818019780648826191512416881663936687171213) (51970315496805670320995509193997869007364575489375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F02LogH4 = N3.frac (925811301791824005056764) (8174287557171057591164025) := rfl
  have hInt19 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8174287557171057591164025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7424330785257952902999358456285409858194939355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21458712944554851824881 : Int) * (925811301791824005056764 : Int) * (7424330785257952902999358456285409858194939355625 : Int) = (19866718965975392260976150875924543677392545084 : Int) * 908254173019006399018225 * 8174287557171057591164025 := rfl
  have hBridge23 : ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH4) = N3.frac (19866718965975392260976150875924543677392545084) (7424330785257952902999358456285409858194939355625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7424330785257952902999358456285409858194939355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51970315496805670320995509193997869007364575489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7424330785257952902999358456285409858194939355625 + (19866718965975392260976150875924543677392545084 : Int) * 7) * (51970315496805670320995509193997869007364575489375 : Int) = (7563397818019780648826191512416881663936687171213 : Int) * 7 * 7424330785257952902999358456285409858194939355625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH4)) = N3.frac (7563397818019780648826191512416881663936687171213) (51970315496805670320995509193997869007364575489375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51970315496805670320995509193997869007364575489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51970315496805670320995509193997869007364575489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7563397818019780648826191512416881663936687171213 : Int) * 51970315496805670320995509193997869007364575489375 = (7563397818019780648826191512416881663936687171213 : Int) * 51970315496805670320995509193997869007364575489375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH4)) = q11EdgeS003G028082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 3 2 q11EdgeS003G028082F02LogH4 q11EdgeS003G028082F02LogH3 q11EdgeS003G028082F02LogH4_exact hBridge32
theorem q11EdgeS003G028082F02LogH2_exact : hsum (q11EdgeS003G028082F02LogY ^ 2) 2 4 = q11EdgeS003G028082F02LogH2 := by
  have hBridge1 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt2 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge6 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge8 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogH2 = N3.frac (9602751967279976347046986870096682246976423842991989272874645334524122528) (47202255923088086792541751535221013145595678479162677134750900898918859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F02LogH3 = N3.frac (7563397818019780648826191512416881663936687171213) (51970315496805670320995509193997869007364575489375) := rfl
  have hInt19 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51970315496805670320995509193997869007364575489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21458712944554851824881 : Int) * (7563397818019780648826191512416881663936687171213 : Int) * (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) = (162300782662358988538636563052479617857288147159453845924465154740350653 : Int) * 908254173019006399018225 * 51970315496805670320995509193997869007364575489375 := rfl
  have hBridge23 : ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH3) = N3.frac (162300782662358988538636563052479617857288147159453845924465154740350653) (47202255923088086792541751535221013145595678479162677134750900898918859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47202255923088086792541751535221013145595678479162677134750900898918859375 + (162300782662358988538636563052479617857288147159453845924465154740350653 : Int) * 5) * (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) = (9602751967279976347046986870096682246976423842991989272874645334524122528 : Int) * 5 * 47202255923088086792541751535221013145595678479162677134750900898918859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH3)) = N3.frac (9602751967279976347046986870096682246976423842991989272874645334524122528) (47202255923088086792541751535221013145595678479162677134750900898918859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9602751967279976347046986870096682246976423842991989272874645334524122528 : Int) * 47202255923088086792541751535221013145595678479162677134750900898918859375 = (9602751967279976347046986870096682246976423842991989272874645334524122528 : Int) * 47202255923088086792541751535221013145595678479162677134750900898918859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH3)) = q11EdgeS003G028082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 2 3 q11EdgeS003G028082F02LogH3 q11EdgeS003G028082F02LogH2 q11EdgeS003G028082F02LogH3_exact hBridge32
theorem q11EdgeS003G028082F02LogH1_exact : hsum (q11EdgeS003G028082F02LogY ^ 2) 1 5 = q11EdgeS003G028082F02LogH1 := by
  have hBridge1 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt2 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge6 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge8 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogH1 = N3.frac (14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293) (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F02LogH2 = N3.frac (9602751967279976347046986870096682246976423842991989272874645334524122528) (47202255923088086792541751535221013145595678479162677134750900898918859375) := rfl
  have hInt19 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47202255923088086792541751535221013145595678479162677134750900898918859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21458712944554851824881 : Int) * (9602751967279976347046986870096682246976423842991989272874645334524122528 : Int) * (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) = (206062697943620397363315921003551258704973581816080888212011724200480871408451964528376043019168 : Int) * 908254173019006399018225 * 47202255923088086792541751535221013145595678479162677134750900898918859375 := rfl
  have hBridge23 : ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH2) = N3.frac (206062697943620397363315921003551258704973581816080888212011724200480871408451964528376043019168) (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 + (206062697943620397363315921003551258704973581816080888212011724200480871408451964528376043019168 : Int) * 3) * (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) = (14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293 : Int) * 3 * 42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH2)) = N3.frac (14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293) (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293 : Int) * 42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 = (14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293 : Int) * 42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH2)) = q11EdgeS003G028082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 1 4 q11EdgeS003G028082F02LogH2 q11EdgeS003G028082F02LogH1 q11EdgeS003G028082F02LogH2_exact hBridge32
theorem q11EdgeS003G028082F02LogH0_exact : hsum (q11EdgeS003G028082F02LogY ^ 2) 0 6 = q11EdgeS003G028082F02LogH0 := by
  have hBridge1 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt2 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge6 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge8 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F02LogH0 = N3.frac (39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508) (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F02LogH1 = N3.frac (14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293) (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375) := rfl
  have hInt19 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21458712944554851824881 : Int) * (14496611337295575992878921825176084859507132948557625746851461499122646669614807815791354988722293 : Int) * (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) = (311078621355805197767415615749607040489526825196998856962612605058969946685631880455864670109725977825096839445576772133 : Int) * 908254173019006399018225 * 42871645918055866786546817712517600802406478100224634575918349324766497394619067553788936837109375 := rfl
  have hBridge23 : ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH1) = N3.frac (311078621355805197767415615749607040489526825196998856962612605058969946685631880455864670109725977825096839445576772133) (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 + (311078621355805197767415615749607040489526825196998856962612605058969946685631880455864670109725977825096839445576772133 : Int) * 1) * (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) = (39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508 : Int) * 1 * 38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH1)) = N3.frac (39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508) (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508 : Int) * 38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 = (39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508 : Int) * 38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F02LogY ^ 2) * q11EdgeS003G028082F02LogH1)) = q11EdgeS003G028082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 0 5 q11EdgeS003G028082F02LogH1 q11EdgeS003G028082F02LogH0 q11EdgeS003G028082F02LogH1_exact hBridge32
theorem q11EdgeS003G028082F02LogP0_exact : (q11EdgeS003G028082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F02LogP0 := by
  have hBridge1 : q11EdgeS003G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082F02LogP1_exact : (q11EdgeS003G028082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F02LogP1 := by
  have hBridge1 : q11EdgeS003G028082F02LogP1 = N3.frac (21458712944554851824881) (908254173019006399018225) := rfl
  have hBridge2 : q11EdgeS003G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt4 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge8 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge10 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21458712944554851824881 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 1 * 908254173019006399018225 := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogP0 * (q11EdgeS003G028082F02LogY ^ 2)) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21458712944554851824881 : Int) * 908254173019006399018225 = (21458712944554851824881 : Int) * 908254173019006399018225 := rfl
  have hBridge19 : (q11EdgeS003G028082F02LogP0 * (q11EdgeS003G028082F02LogY ^ 2)) = q11EdgeS003G028082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 0 q11EdgeS003G028082F02LogP0 q11EdgeS003G028082F02LogP1 q11EdgeS003G028082F02LogP0_exact hBridge19
theorem q11EdgeS003G028082F02LogP2_exact : (q11EdgeS003G028082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F02LogP2 := by
  have hBridge1 : q11EdgeS003G028082F02LogP2 = N3.frac (460476361236805959209459732466901775890664161) (824925642806439211444373161809489984243882150625) := rfl
  have hBridge2 : q11EdgeS003G028082F02LogP1 = N3.frac (21458712944554851824881) (908254173019006399018225) := rfl
  have hBridge3 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt4 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge8 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge10 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge9.trans hBridge8
  have hInt11 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (824925642806439211444373161809489984243882150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21458712944554851824881 : Int) * (21458712944554851824881 : Int) * (824925642806439211444373161809489984243882150625 : Int) = (460476361236805959209459732466901775890664161 : Int) * 908254173019006399018225 * 908254173019006399018225 := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogP1 * (q11EdgeS003G028082F02LogY ^ 2)) = N3.frac (460476361236805959209459732466901775890664161) (824925642806439211444373161809489984243882150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (824925642806439211444373161809489984243882150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (824925642806439211444373161809489984243882150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (460476361236805959209459732466901775890664161 : Int) * 824925642806439211444373161809489984243882150625 = (460476361236805959209459732466901775890664161 : Int) * 824925642806439211444373161809489984243882150625 := rfl
  have hBridge19 : (q11EdgeS003G028082F02LogP1 * (q11EdgeS003G028082F02LogY ^ 2)) = q11EdgeS003G028082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 1 q11EdgeS003G028082F02LogP1 q11EdgeS003G028082F02LogP2 q11EdgeS003G028082F02LogP1_exact hBridge19
theorem q11EdgeS003G028082F02LogP3_exact : (q11EdgeS003G028082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F02LogP3 := by
  have hBridge1 : q11EdgeS003G028082F02LogP3 = N3.frac (9881230053533764035451173924985346570558928654692714682861954789841) (749242157509334710992726214844777986438026642526391700551601601570140625) := rfl
  have hBridge2 : q11EdgeS003G028082F02LogP2 = N3.frac (460476361236805959209459732466901775890664161) (824925642806439211444373161809489984243882150625) := rfl
  have hBridge3 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt4 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge8 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge10 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge9.trans hBridge8
  have hInt11 : (824925642806439211444373161809489984243882150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (749242157509334710992726214844777986438026642526391700551601601570140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (460476361236805959209459732466901775890664161 : Int) * (21458712944554851824881 : Int) * (749242157509334710992726214844777986438026642526391700551601601570140625 : Int) = (9881230053533764035451173924985346570558928654692714682861954789841 : Int) * 824925642806439211444373161809489984243882150625 * 908254173019006399018225 := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogP2 * (q11EdgeS003G028082F02LogY ^ 2)) = N3.frac (9881230053533764035451173924985346570558928654692714682861954789841) (749242157509334710992726214844777986438026642526391700551601601570140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (749242157509334710992726214844777986438026642526391700551601601570140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (749242157509334710992726214844777986438026642526391700551601601570140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9881230053533764035451173924985346570558928654692714682861954789841 : Int) * 749242157509334710992726214844777986438026642526391700551601601570140625 = (9881230053533764035451173924985346570558928654692714682861954789841 : Int) * 749242157509334710992726214844777986438026642526391700551601601570140625 := rfl
  have hBridge19 : (q11EdgeS003G028082F02LogP2 * (q11EdgeS003G028082F02LogY ^ 2)) = q11EdgeS003G028082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 2 q11EdgeS003G028082F02LogP2 q11EdgeS003G028082F02LogP3 q11EdgeS003G028082F02LogP2_exact hBridge19
theorem q11EdgeS003G028082F02LogP4_exact : (q11EdgeS003G028082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F02LogP4 := by
  have hBridge1 : q11EdgeS003G028082F02LogP4 = N3.frac (212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921) (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625) := rfl
  have hBridge2 : q11EdgeS003G028082F02LogP3 = N3.frac (9881230053533764035451173924985346570558928654692714682861954789841) (749242157509334710992726214844777986438026642526391700551601601570140625) := rfl
  have hBridge3 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt4 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge8 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge10 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge9.trans hBridge8
  have hInt11 : (749242157509334710992726214844777986438026642526391700551601601570140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9881230053533764035451173924985346570558928654692714682861954789841 : Int) * (21458712944554851824881 : Int) * (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 : Int) = (212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921 : Int) * 749242157509334710992726214844777986438026642526391700551601601570140625 * 908254173019006399018225 := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogP3 * (q11EdgeS003G028082F02LogY ^ 2)) = N3.frac (212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921) (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921 : Int) * 680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 = (212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921 : Int) * 680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 := rfl
  have hBridge19 : (q11EdgeS003G028082F02LogP3 * (q11EdgeS003G028082F02LogY ^ 2)) = q11EdgeS003G028082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 3 q11EdgeS003G028082F02LogP3 q11EdgeS003G028082F02LogP4 q11EdgeS003G028082F02LogP3_exact hBridge19
theorem q11EdgeS003G028082F02LogP5_exact : (q11EdgeS003G028082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F02LogP5 := by
  have hBridge1 : q11EdgeS003G028082F02LogP5 = N3.frac (4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401) (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625) := rfl
  have hBridge2 : q11EdgeS003G028082F02LogP4 = N3.frac (212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921) (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625) := rfl
  have hBridge3 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt4 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge8 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge10 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge9.trans hBridge8
  have hInt11 : (680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212038479257889413775849971081897272094430734583085919499833219259985685192854197689833921 : Int) * (21458712944554851824881 : Int) * (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 : Int) = (4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401 : Int) * 680502316159616933119790757341549219085817112701978326601878560710579323724112183393475187890625 * 908254173019006399018225 := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogP4 * (q11EdgeS003G028082F02LogY ^ 2)) = N3.frac (4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401) (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401 : Int) * 618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 = (4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401 : Int) * 618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 := rfl
  have hBridge19 : (q11EdgeS003G028082F02LogP4 * (q11EdgeS003G028082F02LogY ^ 2)) = q11EdgeS003G028082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 4 q11EdgeS003G028082F02LogP4 q11EdgeS003G028082F02LogP5 q11EdgeS003G028082F02LogP4_exact hBridge19
theorem q11EdgeS003G028082F02LogP6_exact : (q11EdgeS003G028082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F02LogP6 := by
  have hBridge1 : q11EdgeS003G028082F02LogP6 = N3.frac (97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281) (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625) := rfl
  have hBridge2 : q11EdgeS003G028082F02LogP5 = N3.frac (4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401) (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625) := rfl
  have hBridge3 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hInt4 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge8 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge10 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge9.trans hBridge8
  have hInt11 : (618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4550072859594997014673635696907156333912712573834864954275491687126343248584157562082766389782138909488665588401 : Int) * (21458712944554851824881 : Int) * (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 : Int) = (97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281 : Int) * 618069068401071312141267846072332541056238488015016310294593897448358689096673022204066090626828731788120272408681640625 * 908254173019006399018225 := rfl
  have hBridge15 : (q11EdgeS003G028082F02LogP5 * (q11EdgeS003G028082F02LogY ^ 2)) = N3.frac (97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281) (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281 : Int) * 561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 = (97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281 : Int) * 561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 := rfl
  have hBridge19 : (q11EdgeS003G028082F02LogP5 * (q11EdgeS003G028082F02LogY ^ 2)) = q11EdgeS003G028082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02LogY ^ 2) 5 q11EdgeS003G028082F02LogP5 q11EdgeS003G028082F02LogP6 q11EdgeS003G028082F02LogP5_exact hBridge19
def q11EdgeS003G028082F02LogPositive : QI := ⟨((1734953905151 : Rat) / 549755813888), ((3469907810425 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082F02LogPositive_exact : logPos q11EdgeS003G028082F02LogArgument q11EdgeS003G028082F02LogK = q11EdgeS003G028082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082F02LogArgument q11EdgeS003G028082F02LogK q11EdgeS003G028082F02LogDown q11EdgeS003G028082F02LogUp q11EdgeS003G028082F02LogY q11EdgeS003G028082F02LogH0 q11EdgeS003G028082F02LogP6 q11EdgeS003G028082F02LogPositive
    q11EdgeS003G028082F02LogDown_exact q11EdgeS003G028082F02LogUp_exact q11EdgeS003G028082F02LogY_exact q11EdgeS003G028082F02LogH0_exact q11EdgeS003G028082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F02LogDown = N3.frac (403267886247) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082F02LogUp = N3.frac (806535772495) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082F02LogY = N3.frac (-146487927641) (953023700135) := rfl
  have hBridge7 : q11EdgeS003G028082F02LogH0 = N3.frac (39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508) (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375) := rfl
  have hBridge8 : q11EdgeS003G028082F02LogP6 = N3.frac (97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281) (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (403267886247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403267886246 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (953023700135 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953023700134 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-146487927641 : Int) * 1 < (0 : Int) * 953023700135 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146487927640 rfl
  have hBridge16 : q11EdgeS003G028082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082F02LogY) = N3.frac (146487927641) (953023700135) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-146487927641) (953023700135))
  have hInt18 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-146487927641 : Int) * (39249429930623297862667289918306557127032551570143026405522028144305567359776032279312028379599936080476674001192520131508 : Int) * (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 : Int) = (-5749567651627645307335195920810459741680577259458712588112863181634599457592322830497940714531773917085092173875035836734779708212628 : Int) * 953023700135 * 38938351309267492664899874302556950086543024744946027548559415539246597413090400398856163709490210102651577161746943359375 := rfl
  have hBridge22 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0) = N3.frac (-5749567651627645307335195920810459741680577259458712588112863181634599457592322830497940714531773917085092173875035836734779708212628) (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5749567651627645307335195920810459741680577259458712588112863181634599457592322830497940714531773917085092173875035836734779708212628 : Int) * (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 : Int) = (-11499135303255290614670391841620919483361154518917425176225726363269198915184645660995881429063547834170184347750071673469559416425256 : Int) * 1 * 37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) = N3.frac (-11499135303255290614670391841620919483361154518917425176225726363269198915184645660995881429063547834170184347750071673469559416425256) (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (534993015889643395699744089108885125699494893140479255413134083898300747195837746999360008616635704329437592597198432729679496127267008700018305989990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146487927641 : Int) * (97638707370858873265906298448931470289832231373801598671360570880724409217595468597086256370573792539581904609057136350853842476805281 : Int) * (534993015889643395699744089108885125699494893140479255413134083898300747195837746999360008616635704329437592597198432729679496127267008700018305989990234375 : Int) = (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121 : Int) * 953023700135 * 561363810589242724257745448863537695970118376053516061191247831126846362785850433754449338520946586773350760723784812520369164415341582275390625 := rfl
  have hBridge32 : ((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) = N3.frac (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121) (534993015889643395699744089108885125699494893140479255413134083898300747195837746999360008616635704329437592597198432729679496127267008700018305989990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (953023700135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-146487927641 : Int) * (-146487927641 : Int) * (908254173019006399018225 : Int) = (21458712944554851824881 : Int) * 953023700135 * 953023700135 := rfl
  have hBridge37 : (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) = N3.frac (21458712944554851824881) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082F02LogY ^ 2) = (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogY) := pow_two q11EdgeS003G028082F02LogY
  have hBridge39 : (q11EdgeS003G028082F02LogY ^ 2) = N3.frac (21458712944554851824881) (908254173019006399018225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 908254173019006399018225 - (21458712944554851824881 : Int) * 1) * (908254173019006399018225 : Int) = (886795460074451547193344 : Int) * 1 * 908254173019006399018225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2)) = N3.frac (886795460074451547193344) (908254173019006399018225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (534993015889643395699744089108885125699494893140479255413134083898300747195837746999360008616635704329437592597198432729679496127267008700018305989990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908254173019006399018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (522353094272594804536047385022566712691514465753935729389162134955639847823031917294906618834005274118937661034013845514064353123375301089715814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (886795460074451547193344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121 : Int) * 908254173019006399018225 * (522353094272594804536047385022566712691514465753935729389162134955639847823031917294906618834005274118937661034013845514064353123375301089715814400000000000 : Int) = (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121 : Int) * 534993015889643395699744089108885125699494893140479255413134083898300747195837746999360008616635704329437592597198432729679496127267008700018305989990234375 * (886795460074451547193344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))) = N3.frac (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121) (522353094272594804536047385022566712691514465753935729389162134955639847823031917294906618834005274118937661034013845514064353123375301089715814400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (522353094272594804536047385022566712691514465753935729389162134955639847823031917294906618834005274118937661034013845514064353123375301089715814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121 : Int) * (261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 : Int) = (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121 : Int) * 1 * 522353094272594804536047385022566712691514465753935729389162134955639847823031917294906618834005274118937661034013845514064353123375301089715814400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2)))) = N3.frac (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121) (261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G028082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G028082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G028082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((806535772495 : Int) * 549755813888 - (403267886247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G028082F02LogUp - q11EdgeS003G028082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (806535772494 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (403267886247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (806535772494 : Int) = (1 : Int) * 1099511627776 * (403267886247 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082F02LogUp - q11EdgeS003G028082F02LogDown) / q11EdgeS003G028082F02LogDown) = N3.frac (1) (806535772494) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1096941497972449089525699508547390096652180378083265031717240483406843680428367026319303899551411075649769088171429075579535141559088132288403210240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11499135303255290614670391841620919483361154518917425176225726363269198915184645660995881429063547834170184347750071673469559416425256 : Int) * 261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 - (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121 : Int) * 37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625) * (1096941497972449089525699508547390096652180378083265031717240483406843680428367026319303899551411075649769088171429075579535141559088132288403210240000000000 : Int) = (-339912699450360257740715628839790356210384408133705362251466284928285632595320954327877159568919973572485458597766624387957232190868699012109270236705512777 : Int) * 37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 * 261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) = N3.frac (-339912699450360257740715628839790356210384408133705362251466284928285632595320954327877159568919973572485458597766624387957232190868699012109270236705512777) (1096941497972449089525699508547390096652180378083265031717240483406843680428367026319303899551411075649769088171429075579535141559088132288403210240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1096941497972449089525699508547390096652180378083265031717240483406843680428367026319303899551411075649769088171429075579535141559088132288403210240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-339912699450360257740715628839790356210384408133705362251466284928285632595320954327877159568919973572485458597766624387957232190868699012109270236705512777 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1096941497972449089525699508547390096652180378083265031717240483406843680428367026319303899551411075649769088171429075579535141559088132288403210240000000000) * (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 : Int) = (33806609700621777297104175277578076938439578719273172222199825441609370342056803924094183949203254983753739338443107511285303276799906537992201067190653539223286271 : Int) * 1096941497972449089525699508547390096652180378083265031717240483406843680428367026319303899551411075649769088171429075579535141559088132288403210240000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) + ((q11EdgeS003G028082F02LogK : Rat) * L2.lo)) = N3.frac (33806609700621777297104175277578076938439578719273172222199825441609370342056803924094183949203254983753739338443107511285303276799906537992201067190653539223286271) (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11499135303255290614670391841620919483361154518917425176225726363269198915184645660995881429063547834170184347750071673469559416425256 : Int) * 261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 + (14302891900303147978998871199473223753584685207515018609260389046196008899129598427859459306648189003189219670764526182998548465309064223974672121 : Int) * 37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625) * (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 : Int) = (-1699563496651079828890845929080999190674046643017970032541700643052491823036372397875942663874502576983203354854885895767676061268404459517565653776591334803 : Int) * 37109171641914627575976849847119227063037741913303327815197737586105808576832132473366580960069667246587564241381533340877829541015625 * 261176547136297402268023692511283356345757232876967864694581067477819923911515958647453309417002637059468830517006922757032176561687650544857907200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) = N3.frac (-1699563496651079828890845929080999190674046643017970032541700643052491823036372397875942663874502576983203354854885895767676061268404459517565653776591334803) (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (806535772494 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1699563496651079828890845929080999190674046643017970032541700643052491823036372397875942663874502576983203354854885895767676061268404459517565653776591334803 : Int) * 806535772494 + (1 : Int) * 5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000) * (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 : Int) = (-1699563496644279501271275840621784670125930176669232102645964055946604189342270448784395770551620483916842373406109534977615997884621893211000328976591334803 : Int) * 5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 * 806535772494 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) + ((q11EdgeS003G028082F02LogUp - q11EdgeS003G028082F02LogDown) / q11EdgeS003G028082F02LogDown)) = N3.frac (-1699563496644279501271275840621784670125930176669232102645964055946604189342270448784395770551620483916842373406109534977615997884621893211000328976591334803) (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1699563496644279501271275840621784670125930176669232102645964055946604189342270448784395770551620483916842373406109534977615997884621893211000328976591334803 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000) * (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 : Int) = (33806609701808343288236452310832917442666403624962585232019497078615045340938181531399186135343271701729457145223398260999003257803827101935627631147515711858462209 : Int) * 5484707489862245447628497542736950483260901890416325158586202417034218402141835131596519497757055378248845440857145377897675707795440661442016051200000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) + ((q11EdgeS003G028082F02LogUp - q11EdgeS003G028082F02LogDown) / q11EdgeS003G028082F02LogDown)) + ((q11EdgeS003G028082F02LogK : Rat) * L2.hi)) = N3.frac (33806609701808343288236452310832917442666403624962585232019497078615045340938181531399186135343271701729457145223398260999003257803827101935627631147515711858462209) (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3469907810302 : Int) * 10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 ≤ (33806609700621777297104175277578076938439578719273172222199825441609370342056803924094183949203254983753739338443107511285303276799906537992201067190653539223286271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5119104625306675627607706084145900973291202811002932110756902526934221964253150036450743451370009612892051950677221890842915700750176789784665044650950551243063296 rfl
  have hInt115 : (33806609700621777297104175277578076938439578719273172222199825441609370342056803924094183949203254983753739338443107511285303276799906537992201067190653539223286271 : Int) * 1099511627776 < ((3469907810302 : Int)+1) * 10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5593214690830522512291703179012205439327746193716452964606774068835735852430121704948708692686739172750224300996890175363482166037793252094272555349049448756936703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) + ((q11EdgeS003G028082F02LogK : Rat) * L2.lo))) = N3.frac (3469907810302) 1099511627776 := root129_rdn_cert (3469907810302 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3469907810425 : Int)-1) * 10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 < (33806609701808343288236452310832917442666403624962585232019497078615045340938181531399186135343271701729457145223398260999003257803827101935627631147515711858462209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2859252430061204727289542212549779012483606152016586746316674412689840470133059775765909709781263139560481058701221894983353851854666591882376724033169537770717183 rfl
  have hInt119 : (33806609701808343288236452310832917442666403624962585232019497078615045340938181531399186135343271701729457145223398260999003257803827101935627631147515711858462209 : Int) * 1099511627776 ≤ (3469907810425 : Int) * 10712319316137198139899409263158106412618949004719385075363676595769957816683271741399452144056748785642276251674112066206397866787970041878937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7853066886075993412609867050608327400135342852702798329047002183080117346550211965633542434275485646081795192972890171223044014933303449996560875966830462229282816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) + ((q11EdgeS003G028082F02LogUp - q11EdgeS003G028082F02LogDown) / q11EdgeS003G028082F02LogDown)) + ((q11EdgeS003G028082F02LogK : Rat) * L2.hi))) = N3.frac (3469907810425) 1099511627776 := root129_rup_cert (3469907810425 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082F02LogPositive.lo = N3.frac (1734953905151) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G028082F02LogPositive.hi = N3.frac (3469907810425) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3469907810302 : Int) * 549755813888 = (1734953905151 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) + ((q11EdgeS003G028082F02LogK : Rat) * L2.lo))) = q11EdgeS003G028082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3469907810425 : Int) * 1099511627776 = (3469907810425 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082F02LogY * q11EdgeS003G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F02LogY) * q11EdgeS003G028082F02LogP6) / ((1 : Rat) - (q11EdgeS003G028082F02LogY ^ 2))))) + ((q11EdgeS003G028082F02LogUp - q11EdgeS003G028082F02LogDown) / q11EdgeS003G028082F02LogDown)) + ((q11EdgeS003G028082F02LogK : Rat) * L2.hi))) = q11EdgeS003G028082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082F02LogValue : QI := ⟨((1734953905151 : Rat) / 549755813888), ((3469907810425 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082F02LogValue_exact : logI q11EdgeS003G028082F02LogArgument = q11EdgeS003G028082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082F02LogArgument q11EdgeS003G028082F02LogK q11EdgeS003G028082F02LogPositive q11EdgeS003G028082F02LogValue q11EdgeS003G028082F02LogK_exact q11EdgeS003G028082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F02LogArgument = N3.frac (998464119106380379512140921440260622963481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (998464119106380379512140921440260622963481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998464119106380379512140921440260622963480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F02LogPositive.lo = N3.frac (1734953905151) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G028082F02LogPositive.hi = N3.frac (3469907810425) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G028082F02LogValue.lo = N3.frac (1734953905151) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G028082F02LogValue.hi = N3.frac (3469907810425) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1734953905151 : Int) * 549755813888 = (1734953905151 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G028082F02LogPositive.lo = q11EdgeS003G028082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3469907810425 : Int) * 1099511627776 = (3469907810425 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G028082F02LogPositive.hi = q11EdgeS003G028082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082F02AtanMagnitude : Rat := ((995949936307608279941 : Rat) / 80918746130000000000)
def q11EdgeS003G028082F02AtanReduced : Rat := ((80918746130000000000 : Rat) / 995949936307608279941)
def q11EdgeS003G028082F02AtanRatio : Rat := ((80918746130000000000 : Rat) / 995949936307608279941)
def q11EdgeS003G028082F02AtanDown : Rat := ((89332906235 : Rat) / 1099511627776)
def q11EdgeS003G028082F02AtanUp : Rat := ((22333226559 : Rat) / 274877906944)
def q11EdgeS003G028082F02AtanIndex : Nat := 0
theorem q11EdgeS003G028082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082F02AtanArgument = q11EdgeS003G028082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082F02AtanArgument = N3.frac (995949936307608279941) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (995949936307608279941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 995949936307608279941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082F02AtanMagnitude = N3.frac (995949936307608279941) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (995949936307608279941 : Int) * 80918746130000000000 = (995949936307608279941 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082F02AtanArgument = q11EdgeS003G028082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082F02AtanMagnitude = q11EdgeS003G028082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G028082F02AtanMagnitude = N3.frac (995949936307608279941) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (995949936307608279941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915031190177608279940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (995949936307608279941 : Int) = (80918746130000000000 : Int) * 1 * (995949936307608279941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082F02AtanMagnitude) = N3.frac (80918746130000000000) (995949936307608279941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082F02AtanReduced = N3.frac (80918746130000000000) (995949936307608279941) := rfl
  have hInt14 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 995949936307608279941 = (80918746130000000000 : Int) * 995949936307608279941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082F02AtanMagnitude) = q11EdgeS003G028082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082F02AtanIndex_exact : atIdx q11EdgeS003G028082F02AtanReduced = q11EdgeS003G028082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G028082F02AtanReduced = N3.frac (80918746130000000000) (995949936307608279941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (995949936307608279941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995949936307608279940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (80918746130000000000 : Int) * 8 < (1 : Int) * 995949936307608279941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348599967267608279940 rfl
  have hBridge13 : q11EdgeS003G028082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G028082F02AtanIndex]
theorem q11EdgeS003G028082F02AtanRatio_exact : (q11EdgeS003G028082F02AtanReduced - (q11EdgeS003G028082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082F02AtanReduced * ((q11EdgeS003G028082F02AtanIndex : Rat) / 4)) = q11EdgeS003G028082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G028082F02AtanReduced = N3.frac (80918746130000000000) (995949936307608279941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G028082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G028082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G028082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 1 - (0 : Int) * 995949936307608279941) * (995949936307608279941 : Int) = (80918746130000000000 : Int) * 995949936307608279941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G028082F02AtanReduced - ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (80918746130000000000) (995949936307608279941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 995949936307608279941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G028082F02AtanReduced * ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082F02AtanReduced * ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (80918746130000000000 : Int) * 1 * (995949936307608279941 : Int) = (80918746130000000000 : Int) * 995949936307608279941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F02AtanReduced - ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F02AtanReduced * ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (80918746130000000000) (995949936307608279941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082F02AtanRatio = N3.frac (80918746130000000000) (995949936307608279941) := rfl
  have hInt35 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (995949936307608279941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (80918746130000000000 : Int) * 995949936307608279941 = (80918746130000000000 : Int) * 995949936307608279941 := rfl
  have hBridge38 : ((q11EdgeS003G028082F02AtanReduced - ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F02AtanReduced * ((q11EdgeS003G028082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082F02AtanDown_exact : rdn q11EdgeS003G028082F02AtanRatio = q11EdgeS003G028082F02AtanDown := by
  have hBridge1 : q11EdgeS003G028082F02AtanRatio = N3.frac (80918746130000000000) (995949936307608279941) := rfl
  have hInt2 : 0 < (995949936307608279941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89332906235 : Int) * 995949936307608279941 ≤ (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67407917801015667865 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 < ((89332906235 : Int)+1) * 995949936307608279941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928542018506592612075 rfl
  have hBridge5 : (rdn q11EdgeS003G028082F02AtanRatio) = N3.frac (89332906235) 1099511627776 := root129_rdn_cert (89332906235 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89332906235 : Int) * 1099511627776 = (89332906235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082F02AtanRatio) = q11EdgeS003G028082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082F02AtanUp_exact : rup q11EdgeS003G028082F02AtanRatio = q11EdgeS003G028082F02AtanUp := by
  have hBridge1 : q11EdgeS003G028082F02AtanRatio = N3.frac (80918746130000000000) (995949936307608279941) := rfl
  have hInt2 : 0 < (995949936307608279941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89332906236 : Int)-1) * 995949936307608279941 < (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67407917801015667864 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 ≤ (89332906236 : Int) * 995949936307608279941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928542018506592612076 rfl
  have hBridge5 : (rup q11EdgeS003G028082F02AtanRatio) = N3.frac (89332906236) 1099511627776 := root129_rup_cert (89332906236 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F02AtanUp = N3.frac (22333226559) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89332906236 : Int) * 274877906944 = (22333226559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082F02AtanRatio) = q11EdgeS003G028082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082F02AtanH0 : Rat := ((1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G028082F02AtanH1 : Rat := ((491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G028082F02AtanH2 : Rat := ((1218681153765837388135713310161639679404053230621321386497502845262888230893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G028082F02AtanH3 : Rat := ((143949803503182979609514319335789664311676311694799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G028082F02AtanH4 : Rat := ((13226360702533399204890911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F02AtanP1 : Rat := ((7980368136391301875225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082F02AtanP2 : Rat := ((63686275592329580529358392818754601468800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082F02AtanP3 : Rat := ((508239924462462069532112443062336032041066154990724223894152015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082F02AtanP4 : Rat := ((4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082F02AtanP5 : Rat := ((32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082F02AtanP6 : Rat := ((258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082F02AtanH6_exact : hsum (-q11EdgeS003G028082F02AtanDown ^ 2) 6 0 = q11EdgeS003G028082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge8 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (-7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082F02AtanH5_exact : hsum (-q11EdgeS003G028082F02AtanDown ^ 2) 5 1 = q11EdgeS003G028082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge8 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (-7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7980368136391301875225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH6)) = q11EdgeS003G028082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F02AtanDown ^ 2) 5 0 q11EdgeS003G028082F02AtanH6 q11EdgeS003G028082F02AtanH5 q11EdgeS003G028082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_55961f4d06b3b03a : q11EdgeS003G028082F02AtanH4 = N3.frac (13226360702533399204890911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanH4_exact : hsum (-q11EdgeS003G028082F02AtanDown ^ 2) 4 2 = q11EdgeS003G028082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge8 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (-7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F02AtanH4 = N3.frac (13226360702533399204890911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55961f4d06b3b03a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7980368136391301875225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7980368136391301875225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH5) = N3.frac (-7980368136391301875225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7980368136391301875225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13226360702533399204890911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH5)) = N3.frac (13226360702533399204890911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13226360702533399204890911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13226360702533399204890911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH5)) = q11EdgeS003G028082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F02AtanDown ^ 2) 4 1 q11EdgeS003G028082F02AtanH5 q11EdgeS003G028082F02AtanH4 q11EdgeS003G028082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f454823c5a966eb : q11EdgeS003G028082F02AtanH3 = N3.frac (143949803503182979609514319335789664311676311694799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanH3_exact : hsum (-q11EdgeS003G028082F02AtanDown ^ 2) 3 3 = q11EdgeS003G028082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge8 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (-7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F02AtanH3 = N3.frac (143949803503182979609514319335789664311676311694799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f454823c5a966eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F02AtanH4 = N3.frac (13226360702533399204890911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55961f4d06b3b03a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7980368136391301875225 : Int) * (13226360702533399204890911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-105551227510915613235782729017479233465858579975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH4) = N3.frac (-105551227510915613235782729017479233465858579975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-105551227510915613235782729017479233465858579975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143949803503182979609514319335789664311676311694799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH4)) = N3.frac (143949803503182979609514319335789664311676311694799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143949803503182979609514319335789664311676311694799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143949803503182979609514319335789664311676311694799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH4)) = q11EdgeS003G028082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F02AtanDown ^ 2) 3 2 q11EdgeS003G028082F02AtanH4 q11EdgeS003G028082F02AtanH3 q11EdgeS003G028082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6dce888ba057518b : q11EdgeS003G028082F02AtanH2 = N3.frac (1218681153765837388135713310161639679404053230621321386497502845262888230893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanH2_exact : hsum (-q11EdgeS003G028082F02AtanDown ^ 2) 2 4 = q11EdgeS003G028082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge8 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (-7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F02AtanH2 = N3.frac (1218681153765837388135713310161639679404053230621321386497502845262888230893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6dce888ba057518b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F02AtanH3 = N3.frac (143949803503182979609514319335789664311676311694799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f454823c5a966eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7980368136391301875225 : Int) * (143949803503182979609514319335789664311676311694799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1148772425116590453102371570640570412878621982696510296154050446579454775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH3) = N3.frac (-1148772425116590453102371570640570412878621982696510296154050446579454775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1148772425116590453102371570640570412878621982696510296154050446579454775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218681153765837388135713310161639679404053230621321386497502845262888230893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH3)) = N3.frac (1218681153765837388135713310161639679404053230621321386497502845262888230893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218681153765837388135713310161639679404053230621321386497502845262888230893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218681153765837388135713310161639679404053230621321386497502845262888230893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH3)) = q11EdgeS003G028082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F02AtanDown ^ 2) 2 3 q11EdgeS003G028082F02AtanH3 q11EdgeS003G028082F02AtanH2 q11EdgeS003G028082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28a8c7fb546bf8d2 : q11EdgeS003G028082F02AtanH1 = N3.frac (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanH1_exact : hsum (-q11EdgeS003G028082F02AtanDown ^ 2) 1 5 = q11EdgeS003G028082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge8 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (-7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F02AtanH1 = N3.frac (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28a8c7fb546bf8d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F02AtanH2 = N3.frac (1218681153765837388135713310161639679404053230621321386497502845262888230893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6dce888ba057518b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7980368136391301875225 : Int) * (1218681153765837388135713310161639679404053230621321386497502845262888230893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1945104849586695463681129936912991018417720705061965302925570960061832327855809839659202735265185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH2) = N3.frac (-1945104849586695463681129936912991018417720705061965302925570960061832327855809839659202735265185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1945104849586695463681129936912991018417720705061965302925570960061832327855809839659202735265185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH2)) = N3.frac (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH2)) = q11EdgeS003G028082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F02AtanDown ^ 2) 1 4 q11EdgeS003G028082F02AtanH2 q11EdgeS003G028082F02AtanH1 q11EdgeS003G028082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0c0199dfa875db6 : q11EdgeS003G028082F02AtanH0 = N3.frac (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanH0_exact : hsum (-q11EdgeS003G028082F02AtanDown ^ 2) 0 6 = q11EdgeS003G028082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge8 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (-7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F02AtanH0 = N3.frac (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0c0199dfa875db6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F02AtanH1 = N3.frac (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28a8c7fb546bf8d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7980368136391301875225 : Int) * (491467900448143533569568884188253547454807023959324824554841040446870924327472157215645039347083871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3922094772795497086711286045188742877974980339070808904367029131700499350386476697543785079794392287252417284357651995975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH1) = N3.frac (-3922094772795497086711286045188742877974980339070808904367029131700499350386476697543785079794392287252417284357651995975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3922094772795497086711286045188742877974980339070808904367029131700499350386476697543785079794392287252417284357651995975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH1)) = N3.frac (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F02AtanDown ^ 2)) * q11EdgeS003G028082F02AtanH1)) = q11EdgeS003G028082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F02AtanDown ^ 2) 0 5 q11EdgeS003G028082F02AtanH1 q11EdgeS003G028082F02AtanH0 q11EdgeS003G028082F02AtanH1_exact hBridge33
theorem q11EdgeS003G028082F02AtanP0_exact : (q11EdgeS003G028082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1bcc15fd653c716 : q11EdgeS003G028082F02AtanP1 = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanP1_exact : (q11EdgeS003G028082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G028082F02AtanP1 = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1bcc15fd653c716
  have hBridge2 : q11EdgeS003G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge10 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7980368136391301875225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02AtanP0 * (q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7980368136391301875225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7980368136391301875225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F02AtanP0 * (q11EdgeS003G028082F02AtanDown ^ 2)) = q11EdgeS003G028082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02AtanDown ^ 2) 0 q11EdgeS003G028082F02AtanP0 q11EdgeS003G028082F02AtanP1 q11EdgeS003G028082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e12bce858cbfe206 : q11EdgeS003G028082F02AtanP2 = N3.frac (63686275592329580529358392818754601468800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanP2_exact : (q11EdgeS003G028082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G028082F02AtanP2 = N3.frac (63686275592329580529358392818754601468800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e12bce858cbfe206
  have hBridge2 : q11EdgeS003G028082F02AtanP1 = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1bcc15fd653c716
  have hBridge3 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge10 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7980368136391301875225 : Int) * (7980368136391301875225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63686275592329580529358392818754601468800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02AtanP1 * (q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (63686275592329580529358392818754601468800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63686275592329580529358392818754601468800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63686275592329580529358392818754601468800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F02AtanP1 * (q11EdgeS003G028082F02AtanDown ^ 2)) = q11EdgeS003G028082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02AtanDown ^ 2) 1 q11EdgeS003G028082F02AtanP1 q11EdgeS003G028082F02AtanP2 q11EdgeS003G028082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d5e8f6545d4b3629 : q11EdgeS003G028082F02AtanP3 = N3.frac (508239924462462069532112443062336032041066154990724223894152015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanP3_exact : (q11EdgeS003G028082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G028082F02AtanP3 = N3.frac (508239924462462069532112443062336032041066154990724223894152015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5e8f6545d4b3629
  have hBridge2 : q11EdgeS003G028082F02AtanP2 = N3.frac (63686275592329580529358392818754601468800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e12bce858cbfe206
  have hBridge3 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge10 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63686275592329580529358392818754601468800625 : Int) * (7980368136391301875225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (508239924462462069532112443062336032041066154990724223894152015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02AtanP2 * (q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (508239924462462069532112443062336032041066154990724223894152015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (508239924462462069532112443062336032041066154990724223894152015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (508239924462462069532112443062336032041066154990724223894152015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F02AtanP2 * (q11EdgeS003G028082F02AtanDown ^ 2)) = q11EdgeS003G028082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02AtanDown ^ 2) 2 q11EdgeS003G028082F02AtanP2 q11EdgeS003G028082F02AtanP3 q11EdgeS003G028082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7db9ebd6b74c97e : q11EdgeS003G028082F02AtanP4 = N3.frac (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanP4_exact : (q11EdgeS003G028082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G028082F02AtanP4 = N3.frac (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7db9ebd6b74c97e
  have hBridge2 : q11EdgeS003G028082F02AtanP3 = N3.frac (508239924462462069532112443062336032041066154990724223894152015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5e8f6545d4b3629
  have hBridge3 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge10 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (508239924462462069532112443062336032041066154990724223894152015625 : Int) * (7980368136391301875225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02AtanP3 * (q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F02AtanP3 * (q11EdgeS003G028082F02AtanDown ^ 2)) = q11EdgeS003G028082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02AtanDown ^ 2) 3 q11EdgeS003G028082F02AtanP3 q11EdgeS003G028082F02AtanP4 q11EdgeS003G028082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_588b0fca6690c11f : q11EdgeS003G028082F02AtanP5 = N3.frac (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanP5_exact : (q11EdgeS003G028082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G028082F02AtanP5 = N3.frac (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_588b0fca6690c11f
  have hBridge2 : q11EdgeS003G028082F02AtanP4 = N3.frac (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7db9ebd6b74c97e
  have hBridge3 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge10 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4055941698822154463309060327312130669151047517662767842584371463524538560625276000390625 : Int) * (7980368136391301875225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02AtanP4 * (q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F02AtanP4 * (q11EdgeS003G028082F02AtanDown ^ 2)) = q11EdgeS003G028082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02AtanDown ^ 2) 4 q11EdgeS003G028082F02AtanP4 q11EdgeS003G028082F02AtanP5 q11EdgeS003G028082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e7292752ddf57d9 : q11EdgeS003G028082F02AtanP6 = N3.frac (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanP6_exact : (q11EdgeS003G028082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G028082F02AtanP6 = N3.frac (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e7292752ddf57d9
  have hBridge2 : q11EdgeS003G028082F02AtanP5 = N3.frac (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_588b0fca6690c11f
  have hBridge3 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89332906235 : Int) * (89332906235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7980368136391301875225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F02AtanDown ^ 2) = (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanDown) := pow_two q11EdgeS003G028082F02AtanDown
  have hBridge10 : (q11EdgeS003G028082F02AtanDown ^ 2) = N3.frac (7980368136391301875225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32367907896341127802414187371450896883171266795706888636960304285066005947272386456298360150611039395009765625 : Int) * (7980368136391301875225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F02AtanP5 * (q11EdgeS003G028082F02AtanDown ^ 2)) = N3.frac (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F02AtanP5 * (q11EdgeS003G028082F02AtanDown ^ 2)) = q11EdgeS003G028082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F02AtanDown ^ 2) 5 q11EdgeS003G028082F02AtanP5 q11EdgeS003G028082F02AtanP6 q11EdgeS003G028082F02AtanP5_exact hBridge19
def q11EdgeS003G028082F02AtanSeries : QI := ⟨((2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Rat) / (9009 * 2 ^ 520)), ((2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G028082F02AtanShifted : QI := ⟨((2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Rat) / (9009 * 2 ^ 520)), ((2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G028082F02AtanPositive : QI := ⟨((4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G028082F02AtanValue : QI := ⟨((818985856671 : Rat) / 549755813888), ((25593308021 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_bc325aac2e9d82f5 : q11EdgeS003G028082F02AtanSeries.lo = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e104e1712f41d41 : q11EdgeS003G028082F02AtanSeries.hi = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanSeries_exact : atser q11EdgeS003G028082F02AtanRatio = q11EdgeS003G028082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082F02AtanRatio q11EdgeS003G028082F02AtanDown q11EdgeS003G028082F02AtanUp q11EdgeS003G028082F02AtanH0 q11EdgeS003G028082F02AtanP6 q11EdgeS003G028082F02AtanSeries
    q11EdgeS003G028082F02AtanDown_exact q11EdgeS003G028082F02AtanUp_exact q11EdgeS003G028082F02AtanH0_exact q11EdgeS003G028082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F02AtanDown = N3.frac (89332906235) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082F02AtanUp = N3.frac (22333226559) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G028082F02AtanH0 = N3.frac (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0c0199dfa875db6
  have hBridge7 : q11EdgeS003G028082F02AtanP6 = N3.frac (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e7292752ddf57d9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89332906235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89332906235 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (89332906235 : Int) * (1785577070741432155544840700152898486032511134091581085487279904950968302707284471180800444743341124897828480892756360913593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (159510789035910320680901189604770630616215774303396725012734695034184563658206940315466005862503191351117135638705093080193822405952355 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanH0) = N3.frac (159510789035910320680901189604770630616215774303396725012734695034184563658206940315466005862503191351117135638705093080193822405952355) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89332906235 : Int) * (258307820817609150357638252998836388375674941746607100116097366716497825829031980078590077149198940556803164147431795796250244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23075388336866659265776914771194258646870213525888739204056583675015310102366275017177075292970805062122235754133838329924090224410311279296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanP6) = N3.frac (23075388336866659265776914771194258646870213525888739204056583675015310102366275017177075292970805062122235754133838329924090224410311279296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23075388336866659265776914771194258646870213525888739204056583675015310102366275017177075292970805062122235754133838329924090224410311279296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23075388336866659265776914771194258646870213525888739204056583675015310102366275017177075292970805062122235754133838329924090224410311279296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanP6) / (13 : Rat)) = N3.frac (23075388336866659265776914771194258646870213525888739204056583675015310102366275017177075292970805062122235754133838329924090224410311279296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((159510789035910320680901189604770630616215774303396725012734695034184563658206940315466005862503191351117135638705093080193822405952355 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23075388336866659265776914771194258646870213525888739204056583675015310102366275017177075292970805062122235754133838329924090224410311279296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanH0) - ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanP6) / (13 : Rat))) = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((159510789035910320680901189604770630616215774303396725012734695034184563658206940315466005862503191351117135638705093080193822405952355 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23075388336866659265776914771194258646870213525888739204056583675015310102366275017177075292970805062122235754133838329924090224410311279296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2506877247843999154244704456561357746099250411947881928295919723610837657285751833338874203530179533241929236708313001713743743512618237829662039134274095912615 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanH0) + ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanP6) / (13 : Rat))) = N3.frac (2506877247843999154244704456561357746099250411947881928295919723610837657285751833338874203530179533241929236708313001713743743512618237829662039134274095912615) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22333226559 : Int) * 1099511627776 - (89332906235 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G028082F02AtanUp - q11EdgeS003G028082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2506877247843999154244704456561357746099250411947881928295919723610837657285751833338874203530179533241929236708313001713743743512618237829662039134274095912615 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanH0) + ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F02AtanUp - q11EdgeS003G028082F02AtanDown)) = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082F02AtanSeries.lo = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc325aac2e9d82f5
  have hBridge52 : q11EdgeS003G028082F02AtanSeries.hi = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e104e1712f41d41
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanH0) - ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanP6) / (13 : Rat))) = q11EdgeS003G028082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanH0) + ((q11EdgeS003G028082F02AtanDown * q11EdgeS003G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F02AtanUp - q11EdgeS003G028082F02AtanDown)) = q11EdgeS003G028082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_853abd32552658e8 : q11EdgeS003G028082F02AtanShifted.lo = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74ce6bc803bbae11 : q11EdgeS003G028082F02AtanShifted.hi = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanShifted_exact : atanS q11EdgeS003G028082F02AtanReduced = q11EdgeS003G028082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082F02AtanReduced q11EdgeS003G028082F02AtanRatio q11EdgeS003G028082F02AtanIndex q11EdgeS003G028082F02AtanSeries q11EdgeS003G028082F02AtanShifted
    q11EdgeS003G028082F02AtanIndex_exact q11EdgeS003G028082F02AtanRatio_exact q11EdgeS003G028082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F02AtanSeries.lo = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc325aac2e9d82f5
  have hBridge5 : q11EdgeS003G028082F02AtanSeries.hi = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e104e1712f41d41
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G028082F02AtanSeries.lo) = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G028082F02AtanSeries.hi) = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G028082F02AtanShifted.lo = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_853abd32552658e8
  have hBridge17 : q11EdgeS003G028082F02AtanShifted.hi = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74ce6bc803bbae11
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G028082F02AtanSeries.lo) = q11EdgeS003G028082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G028082F02AtanSeries.hi) = q11EdgeS003G028082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G028082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b37fb6e785ba5456 : q11EdgeS003G028082F02AtanPositive.lo = N3.frac (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4807d153f23b581 : q11EdgeS003G028082F02AtanPositive.hi = N3.frac (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F02AtanPositive_exact : atanP q11EdgeS003G028082F02AtanMagnitude = q11EdgeS003G028082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082F02AtanMagnitude q11EdgeS003G028082F02AtanReduced q11EdgeS003G028082F02AtanShifted q11EdgeS003G028082F02AtanPositive
    q11EdgeS003G028082F02AtanReduced_exact q11EdgeS003G028082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F02AtanMagnitude = N3.frac (995949936307608279941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (995949936307608279941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915031190177608279940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082F02AtanShifted.lo = N3.frac (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_853abd32552658e8
  have hBridge24 : q11EdgeS003G028082F02AtanShifted.hi = N3.frac (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74ce6bc803bbae11
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2506877247872122986934501230573874555542457047196371048963188448708927802335016807333901472001843370924428235876491882536216495778283328642556747296598464108199 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F02AtanShifted.hi) = N3.frac (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2506877247843967171756469559371615379295377536705397366179972841818300834860778262119072323873005725815573179172496900294988514012692963040611006442840990443865 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F02AtanShifted.lo) = N3.frac (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082F02AtanPositive.lo = N3.frac (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b37fb6e785ba5456
  have hBridge46 : q11EdgeS003G028082F02AtanPositive.hi = N3.frac (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4807d153f23b581
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F02AtanShifted.hi) = q11EdgeS003G028082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F02AtanShifted.lo) = q11EdgeS003G028082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082F02AtanValue_exact : atanI q11EdgeS003G028082F02AtanArgument = q11EdgeS003G028082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082F02AtanArgument q11EdgeS003G028082F02AtanMagnitude q11EdgeS003G028082F02AtanPositive q11EdgeS003G028082F02AtanValue
    q11EdgeS003G028082F02AtanMagnitude_exact q11EdgeS003G028082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F02AtanArgument = N3.frac (995949936307608279941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (995949936307608279941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 995949936307608279941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F02AtanPositive.lo = N3.frac (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b37fb6e785ba5456
  have hBridge10 : q11EdgeS003G028082F02AtanPositive.hi = N3.frac (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4807d153f23b581
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637971713342 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219649376060058477716220799189457692887419171748250640958740801923224048354745087479252235674170571393604193943380654959475233089033688844377516982475044800112748749737951232 rfl
  have hInt13 : (4393200151124216563296524989441995768471147235623035106254986766170235119609617102893594904749762610246711639701705716143835499179985499830688642722692282031268948210345218057 : Int) * 1099511627776 < ((1637971713342 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2729348222593575732978661798682526383344553647531946427886756391594582888826226219015085790502236483783629619787138213012728593333154461757366153522793793599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G028082F02AtanPositive.lo) = N3.frac (1637971713342) 1099511627776 := root129_rdn_cert (1637971713342 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637971713344 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223002999230683783295212485659294662210972618900202928720636692074015571356260569527094154745738526505175722896104001329795624475424561947172775341786130105878453218101428223 rfl
  have hInt17 : (4393200151126901711090546984652886617923429127563942046860070848147898594985491178637683606424883093029341168339667351013954988653223967354939323725164309979133738035039530999 : Int) * 1099511627776 ≤ (1637971713344 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2725994599422950427399670112212689414021000200379994140124860501443791365824710736967243871430668528672058090834414866642408201946763588654570895163482708294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G028082F02AtanPositive.hi) = N3.frac (1637971713344) 1099511627776 := root129_rup_cert (1637971713344 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082F02AtanValue.lo = N3.frac (818985856671) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G028082F02AtanValue.hi = N3.frac (25593308021) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637971713342 : Int) * 549755813888 = (818985856671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082F02AtanPositive.lo) = q11EdgeS003G028082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637971713344 : Int) * 17179869184 = (25593308021 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082F02AtanPositive.hi) = q11EdgeS003G028082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082F02 : EV := ⟨⟨((1855605038351 : Rat) / 549755813888), ((3711210077001 : Rat) / 1099511627776)⟩, ⟨((1734953905151 : Rat) / 1099511627776), ((3469907810425 : Rat) / 2199023255552)⟩, ⟨((818985856671 : Rat) / 549755813888), ((25593308021 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS003G028082F02AtU_exact : edge q11EdgeS003G028082F02U q11EdgeS003G028082Y = q11EdgeS003G028082F02 := by
  refine q11Edge082_exact q11EdgeS003G028082F02U q11EdgeS003G028082Y q11EdgeS003G028082F02LogArgument q11EdgeS003G028082F02AtanArgument q11EdgeS003G028082F02LogValue q11EdgeS003G028082F02AtanValue q11EdgeS003G028082F02
    q11EdgeS003G028082F02LogArgument_exact q11EdgeS003G028082F02AtanArgument_exact q11EdgeS003G028082F02LogValue_exact q11EdgeS003G028082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F02U = N3.frac (995949936307608279941) (206243057412379045000) := rfl
  have hBridge5 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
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
  have hInt17 : 0 < (206243057412379045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206243057412379044999 rfl
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (995949936307608279941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 995949936307608279941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082F02LogValue.lo = N3.frac (1734953905151) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G028082F02LogValue.hi = N3.frac (3469907810425) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1734953905151 : Int) * (1099511627776 : Int) = (1734953905151 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.lo) = N3.frac (1734953905151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3469907810425 : Int) * (2199023255552 : Int) = (3469907810425 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.hi) = N3.frac (3469907810425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082F02AtanValue.lo = N3.frac (818985856671) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G028082F02AtanValue.hi = N3.frac (25593308021) (17179869184) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1734953905151 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (635442277375 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.lo) - (1 : Rat)) = N3.frac (635442277375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1814133118183871250085298831360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (995949936307608279941 : Int) * (635442277375 : Int) * (1814133118183871250085298831360 : Int) = (5062949565430342431560924565079 : Int) * 206243057412379045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.lo) - (1 : Rat))) = N3.frac (5062949565430342431560924565079) (1814133118183871250085298831360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (818985856671 : Int) * (177161437322643676766142464 : Int) = (103548919718783149895671875 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.lo) = N3.frac (103548919718783149895671875) (177161437322643676766142464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1814133118183871250085298831360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1814133118183871250085298831360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((5062949565430342431560924565079 : Int) * 177161437322643676766142464 + (103548919718783149895671875 : Int) * 1814133118183871250085298831360) * (1814133118183871250085298831360 : Int) = (6123290503350681886492604565079 : Int) * 1814133118183871250085298831360 * 177161437322643676766142464 := rfl
  have hBridge57 : ((q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.lo)) = N3.frac (6123290503350681886492604565079) (1814133118183871250085298831360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3469907810425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1270884554873 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.hi) - (1 : Rat)) = N3.frac (1270884554873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (995949936307608279941 : Int) * (1270884554873 : Int) * (453533279545967812521324707840000 : Int) = (1265737391480087450056066959702493 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.hi) - (1 : Rat))) = N3.frac (1265737391480087450056066959702493) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5536294916332614898941952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (25593308021 : Int) * (5536294916332614898941952 : Int) = (3235903741215924544890625 : Int) * 41248611482475809 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.hi) = N3.frac (3235903741215924544890625) (5536294916332614898941952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5536294916332614898941952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1265737391480087450056066959702493 : Int) * 5536294916332614898941952 + (3235903741215924544890625 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (1530822625960495988773506959702493 : Int) * 453533279545967812521324707840000 * 5536294916332614898941952 := rfl
  have hBridge77 : ((q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.hi)) = N3.frac (1530822625960495988773506959702493) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1814133118183871250085298831360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3711210076702 : Int) * 1814133118183871250085298831360 ≤ (6123290503350681886492604565079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1627370208687612761763253059584 rfl
  have hInt80 : (6123290503350681886492604565079 : Int) * 1099511627776 < ((3711210076702 : Int)+1) * 1814133118183871250085298831360 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186762909496258488322045771775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.lo))) = N3.frac (3711210076702) 1099511627776 := root129_rdn_cert (3711210076702 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3711210077001 : Int)-1) * 453533279545967812521324707840000 < (1530822625960495988773506959702493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302009541890225921664011435245567 rfl
  have hInt84 : (1530822625960495988773506959702493 : Int) * 1099511627776 ≤ (3711210077001 : Int) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151523737655741890857313272594432 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.hi))) = N3.frac (3711210077001) 1099511627776 := root129_rup_cert (3711210077001 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082F02.g.lo = N3.frac (1855605038351) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3711210076702 : Int) * 549755813888 = (1855605038351 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.lo))) = q11EdgeS003G028082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082F02.g.hi = N3.frac (3711210077001) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3711210077001 : Int) * 1099511627776 = (3711210077001 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F02AtanValue.hi))) = q11EdgeS003G028082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082F02.l.lo = N3.frac (1734953905151) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1734953905151 : Int) * 1099511627776 = (1734953905151 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.lo) = q11EdgeS003G028082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082F02.l.hi = N3.frac (3469907810425) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3469907810425 : Int) * 2199023255552 = (3469907810425 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F02LogValue.hi) = q11EdgeS003G028082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082F02.a.lo = N3.frac (818985856671) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818985856671 : Int) * 549755813888 = (818985856671 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G028082F02AtanValue.lo = q11EdgeS003G028082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082F02.a.hi = N3.frac (25593308021) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (25593308021 : Int) * 17179869184 = (25593308021 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS003G028082F02AtanValue.hi = q11EdgeS003G028082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082F02_exact : edge (q11EdgeS003G028082X + frequencyEdge 2) q11EdgeS003G028082Y = q11EdgeS003G028082F02 := by
  rw [q11EdgeS003G028082F02U_exact]
  exact q11EdgeS003G028082F02AtU_exact

end Li2Lean.P0.Q11Data
end
