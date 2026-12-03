/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082F00U : Rat := ((14535173076069199537941 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082F00LogArgument : Rat := ((211509105525307672376930615929083247898519481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082F00AtanArgument : Rat := ((4845057692023066512647 : Rat) / 162565943550000000000)
theorem q11EdgeS001G015082F00U_exact : q11EdgeS001G015082X + frequencyEdge 0 = q11EdgeS001G015082F00U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 2 + (1 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (14535173076069199537941 : Int) * 5009071115120639045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G015082X + frequencyEdge 0) = N3.frac (14535173076069199537941) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082F00U = N3.frac (14535173076069199537941) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14535173076069199537941 : Int) * 5009071115120639045000 = (14535173076069199537941 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X + frequencyEdge 0) = q11EdgeS001G015082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082F00LogArgument_exact : q11EdgeS001G015082F00U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082F00LogArgument := by
  have hBridge1 : q11EdgeS001G015082F00U = N3.frac (14535173076069199537941) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14535173076069199537941 : Int) * (14535173076069199537941 : Int) * (25090793436335922336315924129178512025000000 : Int) = (211271256351286956297508115929083247898519481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082F00U * q11EdgeS001G015082F00U) = N3.frac (211271256351286956297508115929083247898519481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00U ^ 2) = (q11EdgeS001G015082F00U * q11EdgeS001G015082F00U) := pow_two q11EdgeS001G015082F00U
  have hBridge8 : (q11EdgeS001G015082F00U ^ 2) = N3.frac (211271256351286956297508115929083247898519481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211271256351286956297508115929083247898519481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (211509105525307672376930615929083247898519481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082F00U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (211509105525307672376930615929083247898519481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082F00LogArgument = N3.frac (211509105525307672376930615929083247898519481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211509105525307672376930615929083247898519481 : Int) * 25090793436335922336315924129178512025000000 = (211509105525307672376930615929083247898519481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082F00U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082F00AtanArgument_exact : q11EdgeS001G015082F00U / q11EdgeS001G015082Y = q11EdgeS001G015082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G015082F00U = N3.frac (14535173076069199537941) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14535173076069199537941 : Int) * 1001814223024127809 * (162565943550000000000 : Int) = (4845057692023066512647 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082F00U / q11EdgeS001G015082Y) = N3.frac (4845057692023066512647) (162565943550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082F00AtanArgument = N3.frac (4845057692023066512647) (162565943550000000000) := rfl
  have hInt10 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4845057692023066512647 : Int) * 162565943550000000000 = (4845057692023066512647 : Int) * 162565943550000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082F00U / q11EdgeS001G015082Y) = q11EdgeS001G015082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082F00LogK : Int := 3
def q11EdgeS001G015082F00LogDown : Rat := ((579287980409 : Rat) / 549755813888)
def q11EdgeS001G015082F00LogUp : Rat := ((1158575960819 : Rat) / 1099511627776)
def q11EdgeS001G015082F00LogY : Rat := ((29532166521 : Rat) / 1129043794297)
theorem q11EdgeS001G015082F00LogK_exact : logRed q11EdgeS001G015082F00LogArgument = q11EdgeS001G015082F00LogK := by
  have hBridge1 : q11EdgeS001G015082F00LogArgument = N3.frac (211509105525307672376930615929083247898519481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3278946505169277235347397572769985205918921 : Int) * 211509105525307672376930615929083247898519481 + (-27640697937010521335820518701165440347206481 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082F00LogArgument.num = (211509105525307672376930615929083247898519481 : Int) ∧ q11EdgeS001G015082F00LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (3278946505169277235347397572769985205918921) (-27640697937010521335820518701165440347206481) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211509105525307672376930615929083247898519481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211509105525307672376930615929083247898519481 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211509105525307672376930615929083247898519481 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200726347490687378690527393033428096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211509105525307672376930615929083247898519481 : Int) * 1 * (200726347490687378690527393033428096200000000 : Int) = (211509105525307672376930615929083247898519481 : Int) * 25090793436335922336315924129178512025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082F00LogArgument / pow2z (3 : Int)) = N3.frac (211509105525307672376930615929083247898519481) (200726347490687378690527393033428096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200726347490687378690527393033428096200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200726347490687378690527393033428096199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211509105525307672376930615929083247898519481 : Int) * 3 ≤ (4 : Int) * 200726347490687378690527393033428096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168378073386826497631317724346462641104441557 rfl
  have hBridge42 : (q11EdgeS001G015082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200726347490687378690527393033428096200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200726347490687378690527393033428096199999999 rfl
  have hInt45 : (2 : Int) * 200726347490687378690527393033428096200000000 ≤ (211509105525307672376930615929083247898519481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233074621594548259749737061720393551295558443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G015082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211509105525307672376930615929083247898519481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G015082F00LogDown_exact : rdn (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK) = q11EdgeS001G015082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogArgument = N3.frac (211509105525307672376930615929083247898519481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200726347490687378690527393033428096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211509105525307672376930615929083247898519481 : Int) * 1 * (200726347490687378690527393033428096200000000 : Int) = (211509105525307672376930615929083247898519481 : Int) * 25090793436335922336315924129178512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK) = N3.frac (211509105525307672376930615929083247898519481) (200726347490687378690527393033428096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200726347490687378690527393033428096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158575960818 : Int) * 200726347490687378690527393033428096200000000 ≤ (211509105525307672376930615929083247898519481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65921344737099491943920329082551123156704256 rfl
  have hInt18 : (211509105525307672376930615929083247898519481 : Int) * 1099511627776 < ((1158575960818 : Int)+1) * 200726347490687378690527393033428096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134805002753587886746607063950876973043295743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK)) = N3.frac (1158575960818) 1099511627776 := root129_rdn_cert (1158575960818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F00LogDown = N3.frac (579287980409) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158575960818 : Int) * 549755813888 = (579287980409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK)) = q11EdgeS001G015082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F00LogUp_exact : rup (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK) = q11EdgeS001G015082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogArgument = N3.frac (211509105525307672376930615929083247898519481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200726347490687378690527393033428096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211509105525307672376930615929083247898519481 : Int) * 1 * (200726347490687378690527393033428096200000000 : Int) = (211509105525307672376930615929083247898519481 : Int) * 25090793436335922336315924129178512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK) = N3.frac (211509105525307672376930615929083247898519481) (200726347490687378690527393033428096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200726347490687378690527393033428096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158575960819 : Int)-1) * 200726347490687378690527393033428096200000000 < (211509105525307672376930615929083247898519481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65921344737099491943920329082551123156704255 rfl
  have hInt18 : (211509105525307672376930615929083247898519481 : Int) * 1099511627776 ≤ (1158575960819 : Int) * 200726347490687378690527393033428096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134805002753587886746607063950876973043295744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK)) = N3.frac (1158575960819) 1099511627776 := root129_rup_cert (1158575960819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F00LogUp = N3.frac (1158575960819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158575960819 : Int) * 1099511627776 = (1158575960819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082F00LogArgument / pow2z q11EdgeS001G015082F00LogK)) = q11EdgeS001G015082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F00LogY_exact : logCoordinate q11EdgeS001G015082F00LogDown = q11EdgeS001G015082F00LogY := by
  have hBridge1 : q11EdgeS001G015082F00LogDown = N3.frac (579287980409) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((579287980409 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (29532166521 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082F00LogDown - (1 : Rat)) = N3.frac (29532166521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((579287980409 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1129043794297 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082F00LogDown + (1 : Rat)) = N3.frac (1129043794297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29532166521 : Int) * 549755813888 * (1129043794297 : Int) = (29532166521 : Int) * 549755813888 * (1129043794297 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082F00LogDown - (1 : Rat)) / (q11EdgeS001G015082F00LogDown + (1 : Rat))) = N3.frac (29532166521) (1129043794297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082F00LogDown = ((q11EdgeS001G015082F00LogDown - (1 : Rat)) / (q11EdgeS001G015082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082F00LogDown = N3.frac (29532166521) (1129043794297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt23 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29532166521 : Int) * 1129043794297 = (29532166521 : Int) * 1129043794297 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082F00LogDown = q11EdgeS001G015082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082F00LogH0 : Rat := ((117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628 : Rat) / 117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715)
def q11EdgeS001G015082F00LogH1 : Rat := ((92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979 : Rat) / 277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905)
def q11EdgeS001G015082F00LogH2 : Rat := ((14506915065320918148942922624743027642360885082928778897593669414686436128 : Rat) / 72499126248073473945568568902293798039178929007630065930358158014014146515)
def q11EdgeS001G015082F00LogH3 : Rat := ((1625826974286280924415356483505413740834197729765 : Rat) / 11374732500116633029418563234177371835165124729767)
def q11EdgeS001G015082F00LogH4 : Rat := ((1275453465780095236923388 : Rat) / 11472659004965098047517881)
def q11EdgeS001G015082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F00LogP1 : Rat := ((872148859424073243441 : Rat) / 1274739889440566449724209)
def q11EdgeS001G015082F00LogP2 : Rat := ((760643632994711871978832883440569649520481 : Rat) / 1624961785730947575631223319168195976452160675681)
def q11EdgeS001G015082F00LogP3 : Rat := ((663394476944521324726906278995705237917666071917993988028415121 : Rat) / 2071403607087813541301959111494108515405112257360859026581661657543261329)
def q11EdgeS001G015082F00LogP4 : Rat := ((578578736415393927180448651418169128445553172919227626258867585632045464233238471361 : Rat) / 2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761)
def q11EdgeS001G015082F00LogP5 : Rat := ((504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201 : Rat) / 3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049)
def q11EdgeS001G015082F00LogP6 : Rat := ((440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641 : Rat) / 4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241)
theorem q11EdgeS001G015082F00LogH6_exact : hsum (q11EdgeS001G015082F00LogY ^ 2) 6 0 = q11EdgeS001G015082F00LogH6 := by
  have hBridge1 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt2 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge6 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge8 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082F00LogH5_exact : hsum (q11EdgeS001G015082F00LogY ^ 2) 5 1 = q11EdgeS001G015082F00LogH5 := by
  have hBridge1 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt2 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge6 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge8 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (872148859424073243441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1274739889440566449724209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH6)) = q11EdgeS001G015082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 5 0 q11EdgeS001G015082F00LogH6 q11EdgeS001G015082F00LogH5 q11EdgeS001G015082F00LogH6_exact hBridge32
theorem q11EdgeS001G015082F00LogH4_exact : hsum (q11EdgeS001G015082F00LogY ^ 2) 4 2 = q11EdgeS001G015082F00LogH4 := by
  have hBridge1 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt2 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge6 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge8 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogH4 = N3.frac (1275453465780095236923388) (11472659004965098047517881) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (872148859424073243441 : Int) * (1 : Int) * (1274739889440566449724209 : Int) = (79286259947643022131 : Int) * 1274739889440566449724209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH5) = N3.frac (79286259947643022131) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11472659004965098047517881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1274739889440566449724209 + (79286259947643022131 : Int) * 9) * (11472659004965098047517881 : Int) = (1275453465780095236923388 : Int) * 9 * 1274739889440566449724209 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH5)) = N3.frac (1275453465780095236923388) (11472659004965098047517881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11472659004965098047517881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11472659004965098047517881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1275453465780095236923388 : Int) * 11472659004965098047517881 = (1275453465780095236923388 : Int) * 11472659004965098047517881 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH5)) = q11EdgeS001G015082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 4 1 q11EdgeS001G015082F00LogH5 q11EdgeS001G015082F00LogH4 q11EdgeS001G015082F00LogH5_exact hBridge32
theorem q11EdgeS001G015082F00LogH3_exact : hsum (q11EdgeS001G015082F00LogY ^ 2) 3 3 = q11EdgeS001G015082F00LogH3 := by
  have hBridge1 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt2 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge6 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge8 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogH3 = N3.frac (1625826974286280924415356483505413740834197729765) (11374732500116633029418563234177371835165124729767) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F00LogH4 = N3.frac (1275453465780095236923388) (11472659004965098047517881) := rfl
  have hInt19 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11472659004965098047517881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1624961785730947575631223319168195976452160675681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (872148859424073243441 : Int) * (1275453465780095236923388 : Int) * (1624961785730947575631223319168195976452160675681 : Int) = (123598365047621254876166333888252054576722012 : Int) * 1274739889440566449724209 * 11472659004965098047517881 := rfl
  have hBridge23 : ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH4) = N3.frac (123598365047621254876166333888252054576722012) (1624961785730947575631223319168195976452160675681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1624961785730947575631223319168195976452160675681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11374732500116633029418563234177371835165124729767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1624961785730947575631223319168195976452160675681 + (123598365047621254876166333888252054576722012 : Int) * 7) * (11374732500116633029418563234177371835165124729767 : Int) = (1625826974286280924415356483505413740834197729765 : Int) * 7 * 1624961785730947575631223319168195976452160675681 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH4)) = N3.frac (1625826974286280924415356483505413740834197729765) (11374732500116633029418563234177371835165124729767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11374732500116633029418563234177371835165124729767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11374732500116633029418563234177371835165124729767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1625826974286280924415356483505413740834197729765 : Int) * 11374732500116633029418563234177371835165124729767 = (1625826974286280924415356483505413740834197729765 : Int) * 11374732500116633029418563234177371835165124729767 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH4)) = q11EdgeS001G015082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 3 2 q11EdgeS001G015082F00LogH4 q11EdgeS001G015082F00LogH3 q11EdgeS001G015082F00LogH4_exact hBridge32
theorem q11EdgeS001G015082F00LogH2_exact : hsum (q11EdgeS001G015082F00LogY ^ 2) 2 4 = q11EdgeS001G015082F00LogH2 := by
  have hBridge1 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt2 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge6 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge8 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogH2 = N3.frac (14506915065320918148942922624743027642360885082928778897593669414686436128) (72499126248073473945568568902293798039178929007630065930358158014014146515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F00LogH3 = N3.frac (1625826974286280924415356483505413740834197729765) (11374732500116633029418563234177371835165124729767) := rfl
  have hInt19 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11374732500116633029418563234177371835165124729767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14499825249614694789113713780458759607835785801526013186071631602802829303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (872148859424073243441 : Int) * (1625826974286280924415356483505413740834197729765 : Int) * (14499825249614694789113713780458759607835785801526013186071631602802829303 : Int) = (1417963141244671965841768856853606905019856280553142304407562376721365 : Int) * 1274739889440566449724209 * 11374732500116633029418563234177371835165124729767 := rfl
  have hBridge23 : ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH3) = N3.frac (1417963141244671965841768856853606905019856280553142304407562376721365) (14499825249614694789113713780458759607835785801526013186071631602802829303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14499825249614694789113713780458759607835785801526013186071631602802829303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72499126248073473945568568902293798039178929007630065930358158014014146515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14499825249614694789113713780458759607835785801526013186071631602802829303 + (1417963141244671965841768856853606905019856280553142304407562376721365 : Int) * 5) * (72499126248073473945568568902293798039178929007630065930358158014014146515 : Int) = (14506915065320918148942922624743027642360885082928778897593669414686436128 : Int) * 5 * 14499825249614694789113713780458759607835785801526013186071631602802829303 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH3)) = N3.frac (14506915065320918148942922624743027642360885082928778897593669414686436128) (72499126248073473945568568902293798039178929007630065930358158014014146515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72499126248073473945568568902293798039178929007630065930358158014014146515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72499126248073473945568568902293798039178929007630065930358158014014146515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14506915065320918148942922624743027642360885082928778897593669414686436128 : Int) * 72499126248073473945568568902293798039178929007630065930358158014014146515 = (14506915065320918148942922624743027642360885082928778897593669414686436128 : Int) * 72499126248073473945568568902293798039178929007630065930358158014014146515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH3)) = q11EdgeS001G015082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 2 3 q11EdgeS001G015082F00LogH3 q11EdgeS001G015082F00LogH2 q11EdgeS001G015082F00LogH3_exact hBridge32
theorem q11EdgeS001G015082F00LogH1_exact : hsum (q11EdgeS001G015082F00LogY ^ 2) 1 5 = q11EdgeS001G015082F00LogH1 := by
  have hBridge1 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt2 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge6 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge8 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogH1 = N3.frac (92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979) (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F00LogH2 = N3.frac (14506915065320918148942922624743027642360885082928778897593669414686436128) (72499126248073473945568568902293798039178929007630065930358158014014146515) := rfl
  have hInt19 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72499126248073473945568568902293798039178929007630065930358158014014146515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92417528178006849300439412792683054137793039887330743209797845127289390964734692858050446268481635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (872148859424073243441 : Int) * (14506915065320918148942922624743027642360885082928778897593669414686436128 : Int) * (92417528178006849300439412792683054137793039887330743209797845127289390964734692858050446268481635 : Int) = (12652189427981543756506710162261223849547182642752754797548678152346076890606374960790041436448 : Int) * 1274739889440566449724209 * 72499126248073473945568568902293798039178929007630065930358158014014146515 := rfl
  have hBridge23 : ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH2) = N3.frac (12652189427981543756506710162261223849547182642752754797548678152346076890606374960790041436448) (92417528178006849300439412792683054137793039887330743209797845127289390964734692858050446268481635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92417528178006849300439412792683054137793039887330743209797845127289390964734692858050446268481635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92417528178006849300439412792683054137793039887330743209797845127289390964734692858050446268481635 + (12652189427981543756506710162261223849547182642752754797548678152346076890606374960790041436448 : Int) * 3) * (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 : Int) = (92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979 : Int) * 3 * 92417528178006849300439412792683054137793039887330743209797845127289390964734692858050446268481635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH2)) = N3.frac (92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979) (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979 : Int) * 277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 = (92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979 : Int) * 277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH2)) = q11EdgeS001G015082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 1 4 q11EdgeS001G015082F00LogH2 q11EdgeS001G015082F00LogH1 q11EdgeS001G015082F00LogH2_exact hBridge32
theorem q11EdgeS001G015082F00LogH0_exact : hsum (q11EdgeS001G015082F00LogY ^ 2) 0 6 = q11EdgeS001G015082F00LogH0 := by
  have hBridge1 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt2 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge6 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge8 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F00LogH0 = N3.frac (117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628) (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F00LogH1 = N3.frac (92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979) (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905) := rfl
  have hInt19 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (872148859424073243441 : Int) * (92455484746290793931708932923169837809341681435259001474190491161746429195406511982932816392790979 : Int) * (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) = (26878315189659105900004502581942958849771383127870687173479138542805898235646909947326926268574700014543588438298572913 : Int) * 1274739889440566449724209 * 277252584534020547901318238378049162413379119661992229629393535381868172894204078574151338805444905 := rfl
  have hBridge23 : ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH1) = N3.frac (26878315189659105900004502581942958849771383127870687173479138542805898235646909947326926268574700014543588438298572913) (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 + (26878315189659105900004502581942958849771383127870687173479138542805898235646909947326926268574700014543588438298572913 : Int) * 1) * (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) = (117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628 : Int) * 1 * 117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH1)) = N3.frac (117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628) (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628 : Int) * 117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 = (117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628 : Int) * 117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F00LogY ^ 2) * q11EdgeS001G015082F00LogH1)) = q11EdgeS001G015082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 0 5 q11EdgeS001G015082F00LogH1 q11EdgeS001G015082F00LogH0 q11EdgeS001G015082F00LogH1_exact hBridge32
theorem q11EdgeS001G015082F00LogP0_exact : (q11EdgeS001G015082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F00LogP0 := by
  have hBridge1 : q11EdgeS001G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082F00LogP1_exact : (q11EdgeS001G015082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F00LogP1 := by
  have hBridge1 : q11EdgeS001G015082F00LogP1 = N3.frac (872148859424073243441) (1274739889440566449724209) := rfl
  have hBridge2 : q11EdgeS001G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt4 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge8 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge10 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (872148859424073243441 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1 * 1274739889440566449724209 := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogP0 * (q11EdgeS001G015082F00LogY ^ 2)) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (872148859424073243441 : Int) * 1274739889440566449724209 = (872148859424073243441 : Int) * 1274739889440566449724209 := rfl
  have hBridge19 : (q11EdgeS001G015082F00LogP0 * (q11EdgeS001G015082F00LogY ^ 2)) = q11EdgeS001G015082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 0 q11EdgeS001G015082F00LogP0 q11EdgeS001G015082F00LogP1 q11EdgeS001G015082F00LogP0_exact hBridge19
theorem q11EdgeS001G015082F00LogP2_exact : (q11EdgeS001G015082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F00LogP2 := by
  have hBridge1 : q11EdgeS001G015082F00LogP2 = N3.frac (760643632994711871978832883440569649520481) (1624961785730947575631223319168195976452160675681) := rfl
  have hBridge2 : q11EdgeS001G015082F00LogP1 = N3.frac (872148859424073243441) (1274739889440566449724209) := rfl
  have hBridge3 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt4 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge8 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge10 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge9.trans hBridge8
  have hInt11 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1624961785730947575631223319168195976452160675681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872148859424073243441 : Int) * (872148859424073243441 : Int) * (1624961785730947575631223319168195976452160675681 : Int) = (760643632994711871978832883440569649520481 : Int) * 1274739889440566449724209 * 1274739889440566449724209 := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogP1 * (q11EdgeS001G015082F00LogY ^ 2)) = N3.frac (760643632994711871978832883440569649520481) (1624961785730947575631223319168195976452160675681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1624961785730947575631223319168195976452160675681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1624961785730947575631223319168195976452160675681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (760643632994711871978832883440569649520481 : Int) * 1624961785730947575631223319168195976452160675681 = (760643632994711871978832883440569649520481 : Int) * 1624961785730947575631223319168195976452160675681 := rfl
  have hBridge19 : (q11EdgeS001G015082F00LogP1 * (q11EdgeS001G015082F00LogY ^ 2)) = q11EdgeS001G015082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 1 q11EdgeS001G015082F00LogP1 q11EdgeS001G015082F00LogP2 q11EdgeS001G015082F00LogP1_exact hBridge19
theorem q11EdgeS001G015082F00LogP3_exact : (q11EdgeS001G015082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F00LogP3 := by
  have hBridge1 : q11EdgeS001G015082F00LogP3 = N3.frac (663394476944521324726906278995705237917666071917993988028415121) (2071403607087813541301959111494108515405112257360859026581661657543261329) := rfl
  have hBridge2 : q11EdgeS001G015082F00LogP2 = N3.frac (760643632994711871978832883440569649520481) (1624961785730947575631223319168195976452160675681) := rfl
  have hBridge3 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt4 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge8 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge10 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge9.trans hBridge8
  have hInt11 : (1624961785730947575631223319168195976452160675681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2071403607087813541301959111494108515405112257360859026581661657543261329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (760643632994711871978832883440569649520481 : Int) * (872148859424073243441 : Int) * (2071403607087813541301959111494108515405112257360859026581661657543261329 : Int) = (663394476944521324726906278995705237917666071917993988028415121 : Int) * 1624961785730947575631223319168195976452160675681 * 1274739889440566449724209 := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogP2 * (q11EdgeS001G015082F00LogY ^ 2)) = N3.frac (663394476944521324726906278995705237917666071917993988028415121) (2071403607087813541301959111494108515405112257360859026581661657543261329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2071403607087813541301959111494108515405112257360859026581661657543261329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2071403607087813541301959111494108515405112257360859026581661657543261329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (663394476944521324726906278995705237917666071917993988028415121 : Int) * 2071403607087813541301959111494108515405112257360859026581661657543261329 = (663394476944521324726906278995705237917666071917993988028415121 : Int) * 2071403607087813541301959111494108515405112257360859026581661657543261329 := rfl
  have hBridge19 : (q11EdgeS001G015082F00LogP2 * (q11EdgeS001G015082F00LogY ^ 2)) = q11EdgeS001G015082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 2 q11EdgeS001G015082F00LogP2 q11EdgeS001G015082F00LogP3 q11EdgeS001G015082F00LogP2_exact hBridge19
theorem q11EdgeS001G015082F00LogP4_exact : (q11EdgeS001G015082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F00LogP4 := by
  have hBridge1 : q11EdgeS001G015082F00LogP4 = N3.frac (578578736415393927180448651418169128445553172919227626258867585632045464233238471361) (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761) := rfl
  have hBridge2 : q11EdgeS001G015082F00LogP3 = N3.frac (663394476944521324726906278995705237917666071917993988028415121) (2071403607087813541301959111494108515405112257360859026581661657543261329) := rfl
  have hBridge3 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt4 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge8 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge10 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge9.trans hBridge8
  have hInt11 : (2071403607087813541301959111494108515405112257360859026581661657543261329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (663394476944521324726906278995705237917666071917993988028415121 : Int) * (872148859424073243441 : Int) * (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 : Int) = (578578736415393927180448651418169128445553172919227626258867585632045464233238471361 : Int) * 2071403607087813541301959111494108515405112257360859026581661657543261329 * 1274739889440566449724209 := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogP3 * (q11EdgeS001G015082F00LogY ^ 2)) = N3.frac (578578736415393927180448651418169128445553172919227626258867585632045464233238471361) (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578578736415393927180448651418169128445553172919227626258867585632045464233238471361 : Int) * 2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 = (578578736415393927180448651418169128445553172919227626258867585632045464233238471361 : Int) * 2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 := rfl
  have hBridge19 : (q11EdgeS001G015082F00LogP3 * (q11EdgeS001G015082F00LogY ^ 2)) = q11EdgeS001G015082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 3 q11EdgeS001G015082F00LogP3 q11EdgeS001G015082F00LogP4 q11EdgeS001G015082F00LogP3_exact hBridge19
theorem q11EdgeS001G015082F00LogP5_exact : (q11EdgeS001G015082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F00LogP5 := by
  have hBridge1 : q11EdgeS001G015082F00LogP5 = N3.frac (504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201) (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049) := rfl
  have hBridge2 : q11EdgeS001G015082F00LogP4 = N3.frac (578578736415393927180448651418169128445553172919227626258867585632045464233238471361) (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761) := rfl
  have hBridge3 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt4 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge8 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge10 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge9.trans hBridge8
  have hInt11 : (2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (578578736415393927180448651418169128445553172919227626258867585632045464233238471361 : Int) * (872148859424073243441 : Int) * (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 : Int) = (504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201 : Int) * 2640500805085909980012554651219515832508372568209449805994224146493982598992419795944298464813761 * 1274739889440566449724209 := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogP4 * (q11EdgeS001G015082F00LogY ^ 2)) = N3.frac (504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201) (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201 : Int) * 3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 = (504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201 : Int) * 3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 := rfl
  have hBridge19 : (q11EdgeS001G015082F00LogP4 * (q11EdgeS001G015082F00LogY ^ 2)) = q11EdgeS001G015082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 4 q11EdgeS001G015082F00LogP4 q11EdgeS001G015082F00LogP5 q11EdgeS001G015082F00LogP4_exact hBridge19
theorem q11EdgeS001G015082F00LogP6_exact : (q11EdgeS001G015082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F00LogP6 := by
  have hBridge1 : q11EdgeS001G015082F00LogP6 = N3.frac (440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641) (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241) := rfl
  have hBridge2 : q11EdgeS001G015082F00LogP5 = N3.frac (504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201) (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049) := rfl
  have hBridge3 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hInt4 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge8 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge10 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge9.trans hBridge8
  have hInt11 : (3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (504606785051707324963628899023552364931271030083135942016235389221242563193866572676962323768280059593201 : Int) * (872148859424073243441 : Int) * (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 : Int) = (440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641 : Int) * 3365951704342939588575811082080253285786593240402485781134252401663870798687709510937579686669749627252703577008998040049 * 1274739889440566449724209 := rfl
  have hBridge15 : (q11EdgeS001G015082F00LogP5 * (q11EdgeS001G015082F00LogY ^ 2)) = N3.frac (440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641) (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641 : Int) * 4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 = (440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641 : Int) * 4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 := rfl
  have hBridge19 : (q11EdgeS001G015082F00LogP5 * (q11EdgeS001G015082F00LogY ^ 2)) = q11EdgeS001G015082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00LogY ^ 2) 5 q11EdgeS001G015082F00LogP5 q11EdgeS001G015082F00LogP6 q11EdgeS001G015082F00LogP5_exact hBridge19
def q11EdgeS001G015082F00LogPositive : QI := ⟨((1171951338499 : Rat) / 549755813888), ((292987834625 : Rat) / 137438953472)⟩
theorem q11EdgeS001G015082F00LogPositive_exact : logPos q11EdgeS001G015082F00LogArgument q11EdgeS001G015082F00LogK = q11EdgeS001G015082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082F00LogArgument q11EdgeS001G015082F00LogK q11EdgeS001G015082F00LogDown q11EdgeS001G015082F00LogUp q11EdgeS001G015082F00LogY q11EdgeS001G015082F00LogH0 q11EdgeS001G015082F00LogP6 q11EdgeS001G015082F00LogPositive
    q11EdgeS001G015082F00LogDown_exact q11EdgeS001G015082F00LogUp_exact q11EdgeS001G015082F00LogY_exact q11EdgeS001G015082F00LogH0_exact q11EdgeS001G015082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F00LogDown = N3.frac (579287980409) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082F00LogUp = N3.frac (1158575960819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082F00LogY = N3.frac (29532166521) (1129043794297) := rfl
  have hBridge7 : q11EdgeS001G015082F00LogH0 = N3.frac (117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628) (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715) := rfl
  have hBridge8 : q11EdgeS001G015082F00LogP6 = N3.frac (440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641) (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (579287980409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579287980408 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1129043794297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129043794296 rfl
  have hInt15 : (0 : Int) * 1129043794297 ≤ (29532166521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532166521 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G015082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29532166521 : Int) * (117835187967192544706053392375390807961380534797214873026872313196778283852305479792762615959709811653859168783753229974628 : Int) * (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 : Int) = (3479928393080465715128905780346993083168222490679384597247464461131722119442890799000666145145722384599315384804445426982322701029188 : Int) * 1129043794297 * 117808309652002885600153387872808865002530763414087002339698834058235477954069832882815289033441236953844625195314931401715 := rfl
  have hBridge21 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0) = N3.frac (3479928393080465715128905780346993083168222490679384597247464461131722119442890799000666145145722384599315384804445426982322701029188) (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3479928393080465715128905780346993083168222490679384597247464461131722119442890799000666145145722384599315384804445426982322701029188 : Int) * (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 : Int) = (6959856786160931430257811560693986166336444981358769194494928922263444238885781598001332290291444769198630769608890853964645402058376 : Int) * 1 * 133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) = N3.frac (6959856786160931430257811560693986166336444981358769194494928922263444238885781598001332290291444769198630769608890853964645402058376) (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4844402776757516971289059590635544986778361432323872610916285730457773694387257001417226237361218761618795714573468395032159848590947331121075426176571687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29532166521 : Int) * (440092232040495035468184200974801303767957371552871857745346396992075450639345512068276671813403796946433146493392515101444641 : Int) * (4844402776757516971289059590635544986778361432323872610916285730457773694387257001417226237361218761618795714573468395032159848590947331121075426176571687577 : Int) = (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961 : Int) * 1129043794297 * 4290712903456405021400354377466813954845331436040654747544904596000938675169741214566042862138174979919120609007563061948785326915457177586846241 := rfl
  have hBridge31 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) = N3.frac (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961) (4844402776757516971289059590635544986778361432323872610916285730457773694387257001417226237361218761618795714573468395032159848590947331121075426176571687577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1129043794297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29532166521 : Int) * (29532166521 : Int) * (1274739889440566449724209 : Int) = (872148859424073243441 : Int) * 1129043794297 * 1129043794297 := rfl
  have hBridge36 : (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) = N3.frac (872148859424073243441) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G015082F00LogY ^ 2) = (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogY) := pow_two q11EdgeS001G015082F00LogY
  have hBridge38 : (q11EdgeS001G015082F00LogY ^ 2) = N3.frac (872148859424073243441) (1274739889440566449724209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1274739889440566449724209 - (872148859424073243441 : Int) * 1) * (1274739889440566449724209 : Int) = (1273867740581142376480768 : Int) * 1 * 1274739889440566449724209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2)) = N3.frac (1273867740581142376480768) (1274739889440566449724209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4844402776757516971289059590635544986778361432323872610916285730457773694387257001417226237361218761618795714573468395032159848590947331121075426176571687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1274739889440566449724209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4841088343443443708122954858945091853579829182145605929409405744995445949047392933321096044269798365599352633507568277529019709982070124535168214318872264704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1273867740581142376480768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961 : Int) * 1274739889440566449724209 * (4841088343443443708122954858945091853579829182145605929409405744995445949047392933321096044269798365599352633507568277529019709982070124535168214318872264704 : Int) = (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961 : Int) * 4844402776757516971289059590635544986778361432323872610916285730457773694387257001417226237361218761618795714573468395032159848590947331121075426176571687577 * (1273867740581142376480768 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))) = N3.frac (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961) (4841088343443443708122954858945091853579829182145605929409405744995445949047392933321096044269798365599352633507568277529019709982070124535168214318872264704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4841088343443443708122954858945091853579829182145605929409405744995445949047392933321096044269798365599352633507568277529019709982070124535168214318872264704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961 : Int) * (2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 : Int) = (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961 : Int) * 1 * 4841088343443443708122954858945091853579829182145605929409405744995445949047392933321096044269798365599352633507568277529019709982070124535168214318872264704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2)))) = N3.frac (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961) (2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G015082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G015082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G015082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G015082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1158575960819 : Int) * 549755813888 - (579287980409 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G015082F00LogUp - q11EdgeS001G015082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158575960818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (579287980409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1158575960818 : Int) = (1 : Int) * 1099511627776 * (579287980409 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G015082F00LogUp - q11EdgeS001G015082F00LogDown) / q11EdgeS001G015082F00LogDown) = N3.frac (1) (1158575960818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6959856786160931430257811560693986166336444981358769194494928922263444238885781598001332290291444769198630769608890853964645402058376 : Int) * 2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 - (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961 : Int) * 133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355) * (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) = (4432968519477578354561534335801974801958007467308607626053400418867814827514986227396038875572694252373736266107661069127709083857962610732716817900461417749 : Int) * 133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 * 2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) = N3.frac (4432968519477578354561534335801974801958007467308607626053400418867814827514986227396038875572694252373736266107661069127709083857962610732716817900461417749) (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G015082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4432968519477578354561534335801974801958007467308607626053400418867814827514986227396038875572694252373736266107661069127709083857962610732716817900461417749 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320) * (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 : Int) = (17223479477376760165967001943838874737536587369589603390132908016072859432913332117989266195554263442820564994273099058132600822703486445690998936858642432622581513530205957 : Int) * 84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) + ((q11EdgeS001G015082F00LogK : Rat) * L2.lo)) = N3.frac (17223479477376760165967001943838874737536587369589603390132908016072859432913332117989266195554263442820564994273099058132600822703486445690998936858642432622581513530205957) (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6959856786160931430257811560693986166336444981358769194494928922263444238885781598001332290291444769198630769608890853964645402058376 : Int) * 2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 + (12996877081218471002720217020689162627763221840728880058710193408797345725677267576854361793493107971235734999236854982190870345675063961 : Int) * 133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355) * (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) = (4432968519477578355471315731487267772148422658756849009996825947718836431624699766011853076370102982753541591652178627114210533804542459486077742097715895019 : Int) * 133010740929213225623590005049115266577515385632508818901684288117377154689962298811318471697719227889353785892318214857650576333019355 * 2420544171721721854061477429472545926789914591072802964704702872497722974523696466660548022134899182799676316753784138764509854991035062267584107159436132352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) = N3.frac (4432968519477578355471315731487267772148422658756849009996825947718836431624699766011853076370102982753541591652178627114210533804542459486077742097715895019) (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158575960818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4432968519477578355471315731487267772148422658756849009996825947718836431624699766011853076370102982753541591652178627114210533804542459486077742097715895019 : Int) * 1158575960818 + (1 : Int) * 84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320) * (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) = (4432968519550701783606701261735458271706621051548497065066068015125469475692690330964290976257154824108089518893797266087816026340697406141549068134197697259 : Int) * 84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 * 1158575960818 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) + ((q11EdgeS001G015082F00LogUp - q11EdgeS001G015082F00LogDown) / q11EdgeS001G015082F00LogDown)) = N3.frac (4432968519550701783606701261735458271706621051548497065066068015125469475692690330964290976257154824108089518893797266087816026340697406141549068134197697259) (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G015082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4432968519550701783606701261735458271706621051548497065066068015125469475692690330964290976257154824108089518893797266087816026340697406141549068134197697259 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320) * (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 : Int) = (17223479477383733759612033306750505774717017659271467819733204859441418217347812585325969783373310293095004881807269267173631034699744430804057578769938796553102175003646203 : Int) * 84719046010260264892151710031539107437647010687548103764664600537420304108329376333119180774721471397988671086382444856757844924686227179365443750580264632320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) + ((q11EdgeS001G015082F00LogUp - q11EdgeS001G015082F00LogDown) / q11EdgeS001G015082F00LogDown)) + ((q11EdgeS001G015082F00LogK : Rat) * L2.hi)) = N3.frac (17223479477383733759612033306750505774717017659271467819733204859441418217347812585325969783373310293095004881807269267173631034699744430804057578769938796553102175003646203) (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343902676998 : Int) * 8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 ≤ (17223479477376760165967001943838874737536587369589603390132908016072859432913332117989266195554263442820564994273099058132600822703486445690998936858642432622581513530205957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5519978233159946946311710500902613849534456273243282508187018733741619098699017901616740782279630933063688173891178625315091317042042139159045518032668596842519925601861632 rfl
  have hInt114 : (17223479477376760165967001943838874737536587369589603390132908016072859432913332117989266195554263442820564994273099058132600822703486445690998936858642432622581513530205957 : Int) * 1099511627776 < ((2343902676998 : Int)+1) * 8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2559459595882513008155272343596889041781672523100340058480976770391634390635982740503542418434620718508412569057586638886821078882166232896527349416163403157480074398138367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) + ((q11EdgeS001G015082F00LogK : Rat) * L2.lo))) = N3.frac (2343902676998) 1099511627776 := root129_rdn_cert (2343902676998 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343902677000 : Int)-1) * 8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 < (17223479477383733759612033306750505774717017659271467819733204859441418217347812585325969783373310293095004881807269267173631034699744430804057578769938796553102175003646203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5108087704214289961383964189781196178420303653275799246477603402307875871620178572436025663620532350849444795091733725113158553614916529136833558180702460705055395731734527 rfl
  have hInt118 : (17223479477383733759612033306750505774717017659271467819733204859441418217347812585325969783373310293095004881807269267173631034699744430804057578769938796553102175003646203 : Int) * 1099511627776 ≤ (2343902677000 : Int) * 8079437829042459954466982844499502891316128796343622566667995504133253489335000642120283200714251651572100742948765264201912395924208372055572867448832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2971350124828169993083018654718306712895825143067823320190392101825377617714822069684257537093719300722655947857031539088753842309291842918739309268129539294944604268265472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) + ((q11EdgeS001G015082F00LogUp - q11EdgeS001G015082F00LogDown) / q11EdgeS001G015082F00LogDown)) + ((q11EdgeS001G015082F00LogK : Rat) * L2.hi))) = N3.frac (2343902677000) 1099511627776 := root129_rup_cert (2343902677000 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G015082F00LogPositive.lo = N3.frac (1171951338499) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G015082F00LogPositive.hi = N3.frac (292987834625) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343902676998 : Int) * 549755813888 = (1171951338499 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) + ((q11EdgeS001G015082F00LogK : Rat) * L2.lo))) = q11EdgeS001G015082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343902677000 : Int) * 137438953472 = (292987834625 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F00LogY * q11EdgeS001G015082F00LogP6) / ((1 : Rat) - (q11EdgeS001G015082F00LogY ^ 2))))) + ((q11EdgeS001G015082F00LogUp - q11EdgeS001G015082F00LogDown) / q11EdgeS001G015082F00LogDown)) + ((q11EdgeS001G015082F00LogK : Rat) * L2.hi))) = q11EdgeS001G015082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G015082F00LogValue : QI := ⟨((1171951338499 : Rat) / 549755813888), ((292987834625 : Rat) / 137438953472)⟩
theorem q11EdgeS001G015082F00LogValue_exact : logI q11EdgeS001G015082F00LogArgument = q11EdgeS001G015082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082F00LogArgument q11EdgeS001G015082F00LogK q11EdgeS001G015082F00LogPositive q11EdgeS001G015082F00LogValue q11EdgeS001G015082F00LogK_exact q11EdgeS001G015082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F00LogArgument = N3.frac (211509105525307672376930615929083247898519481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (211509105525307672376930615929083247898519481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211509105525307672376930615929083247898519480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F00LogPositive.lo = N3.frac (1171951338499) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G015082F00LogPositive.hi = N3.frac (292987834625) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G015082F00LogValue.lo = N3.frac (1171951338499) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G015082F00LogValue.hi = N3.frac (292987834625) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1171951338499 : Int) * 549755813888 = (1171951338499 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G015082F00LogPositive.lo = q11EdgeS001G015082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292987834625 : Int) * 137438953472 = (292987834625 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G015082F00LogPositive.hi = q11EdgeS001G015082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082F00AtanMagnitude : Rat := ((4845057692023066512647 : Rat) / 162565943550000000000)
def q11EdgeS001G015082F00AtanReduced : Rat := ((162565943550000000000 : Rat) / 4845057692023066512647)
def q11EdgeS001G015082F00AtanRatio : Rat := ((162565943550000000000 : Rat) / 4845057692023066512647)
def q11EdgeS001G015082F00AtanDown : Rat := ((18445925371 : Rat) / 549755813888)
def q11EdgeS001G015082F00AtanUp : Rat := ((36891850743 : Rat) / 1099511627776)
def q11EdgeS001G015082F00AtanIndex : Nat := 0
theorem q11EdgeS001G015082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082F00AtanArgument = q11EdgeS001G015082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082F00AtanArgument = N3.frac (4845057692023066512647) (162565943550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt5 : (0 : Int) * 162565943550000000000 ≤ (4845057692023066512647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845057692023066512647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082F00AtanMagnitude = N3.frac (4845057692023066512647) (162565943550000000000) := rfl
  have hInt8 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845057692023066512647 : Int) * 162565943550000000000 = (4845057692023066512647 : Int) * 162565943550000000000 := rfl
  have hBridge11 : q11EdgeS001G015082F00AtanArgument = q11EdgeS001G015082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082F00AtanMagnitude = q11EdgeS001G015082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G015082F00AtanMagnitude = N3.frac (4845057692023066512647) (162565943550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt5 : (1 : Int) * 162565943550000000000 < (4845057692023066512647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4682491748473066512646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 162565943550000000000 * (4845057692023066512647 : Int) = (162565943550000000000 : Int) * 1 * (4845057692023066512647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082F00AtanMagnitude) = N3.frac (162565943550000000000) (4845057692023066512647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082F00AtanReduced = N3.frac (162565943550000000000) (4845057692023066512647) := rfl
  have hInt14 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (162565943550000000000 : Int) * 4845057692023066512647 = (162565943550000000000 : Int) * 4845057692023066512647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082F00AtanMagnitude) = q11EdgeS001G015082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082F00AtanIndex_exact : atIdx q11EdgeS001G015082F00AtanReduced = q11EdgeS001G015082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G015082F00AtanReduced = N3.frac (162565943550000000000) (4845057692023066512647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4845057692023066512647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4845057692023066512646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (162565943550000000000 : Int) * 8 < (1 : Int) * 4845057692023066512647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3544530143623066512646 rfl
  have hBridge13 : q11EdgeS001G015082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082F00AtanIndex]
theorem q11EdgeS001G015082F00AtanRatio_exact : (q11EdgeS001G015082F00AtanReduced - (q11EdgeS001G015082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082F00AtanReduced * ((q11EdgeS001G015082F00AtanIndex : Rat) / 4)) = q11EdgeS001G015082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G015082F00AtanReduced = N3.frac (162565943550000000000) (4845057692023066512647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((162565943550000000000 : Int) * 1 - (0 : Int) * 4845057692023066512647) * (4845057692023066512647 : Int) = (162565943550000000000 : Int) * 4845057692023066512647 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082F00AtanReduced - ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (162565943550000000000) (4845057692023066512647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162565943550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4845057692023066512647 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082F00AtanReduced * ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082F00AtanReduced * ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (162565943550000000000 : Int) * 1 * (4845057692023066512647 : Int) = (162565943550000000000 : Int) * 4845057692023066512647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F00AtanReduced - ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F00AtanReduced * ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (162565943550000000000) (4845057692023066512647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082F00AtanRatio = N3.frac (162565943550000000000) (4845057692023066512647) := rfl
  have hInt35 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4845057692023066512647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (162565943550000000000 : Int) * 4845057692023066512647 = (162565943550000000000 : Int) * 4845057692023066512647 := rfl
  have hBridge38 : ((q11EdgeS001G015082F00AtanReduced - ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F00AtanReduced * ((q11EdgeS001G015082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082F00AtanDown_exact : rdn q11EdgeS001G015082F00AtanRatio = q11EdgeS001G015082F00AtanDown := by
  have hBridge1 : q11EdgeS001G015082F00AtanRatio = N3.frac (162565943550000000000) (4845057692023066512647) := rfl
  have hInt2 : 0 < (4845057692023066512647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36891850742 : Int) * 4845057692023066512647 ≤ (162565943550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3107854239088420665926 rfl
  have hInt4 : (162565943550000000000 : Int) * 1099511627776 < ((36891850742 : Int)+1) * 4845057692023066512647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1737203452934645846720 rfl
  have hBridge5 : (rdn q11EdgeS001G015082F00AtanRatio) = N3.frac (36891850742) 1099511627776 := root129_rdn_cert (36891850742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36891850742 : Int) * 549755813888 = (18445925371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082F00AtanRatio) = q11EdgeS001G015082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082F00AtanUp_exact : rup q11EdgeS001G015082F00AtanRatio = q11EdgeS001G015082F00AtanUp := by
  have hBridge1 : q11EdgeS001G015082F00AtanRatio = N3.frac (162565943550000000000) (4845057692023066512647) := rfl
  have hInt2 : 0 < (4845057692023066512647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36891850743 : Int)-1) * 4845057692023066512647 < (162565943550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3107854239088420665925 rfl
  have hInt4 : (162565943550000000000 : Int) * 1099511627776 ≤ (36891850743 : Int) * 4845057692023066512647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1737203452934645846721 rfl
  have hBridge5 : (rup q11EdgeS001G015082F00AtanRatio) = N3.frac (36891850743) 1099511627776 := root129_rup_cert (36891850743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F00AtanUp = N3.frac (36891850743) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36891850743 : Int) * 1099511627776 = (36891850743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082F00AtanRatio) = q11EdgeS001G015082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082F00AtanH0 : Rat := ((8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G015082F00AtanH1 : Rat := ((9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G015082F00AtanH2 : Rat := ((19116269760027313202274857971338713905285291985241982883739186086185319917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G015082F00AtanH3 : Rat := ((9035130386814614939246351263469160763645249898959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G015082F00AtanH4 : Rat := ((3321483734475097717053215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G015082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F00AtanP1 : Rat := ((340252162792501487641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G015082F00AtanP2 : Rat := ((115771534284974933744191667597198075744881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G015082F00AtanP3 : Rat := ((39391514930268958469591640068999297128251571673882791690515721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G015082F00AtanP4 : Rat := ((13403048150697126543437578757997861440826955402259328528142057886642624162997704161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G015082F00AtanP5 : Rat := ((4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G015082F00AtanP6 : Rat := ((1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G015082F00AtanH6_exact : hsum (-q11EdgeS001G015082F00AtanDown ^ 2) 6 0 = q11EdgeS001G015082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge8 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (-340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082F00AtanH5_exact : hsum (-q11EdgeS001G015082F00AtanDown ^ 2) 5 1 = q11EdgeS001G015082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge8 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (-340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-340252162792501487641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH6)) = q11EdgeS001G015082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F00AtanDown ^ 2) 5 0 q11EdgeS001G015082F00AtanH6 q11EdgeS001G015082F00AtanH5 q11EdgeS001G015082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e298d0b6c12376f : q11EdgeS001G015082F00AtanH4 = N3.frac (3321483734475097717053215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanH4_exact : hsum (-q11EdgeS001G015082F00AtanDown ^ 2) 4 2 = q11EdgeS001G015082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge8 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (-340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F00AtanH4 = N3.frac (3321483734475097717053215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e298d0b6c12376f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-340252162792501487641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-340252162792501487641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH5) = N3.frac (-340252162792501487641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-340252162792501487641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321483734475097717053215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH5)) = N3.frac (3321483734475097717053215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321483734475097717053215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321483734475097717053215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH5)) = q11EdgeS001G015082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F00AtanDown ^ 2) 4 1 q11EdgeS001G015082F00AtanH5 q11EdgeS001G015082F00AtanH4 q11EdgeS001G015082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e306ef0887f2341c : q11EdgeS001G015082F00AtanH3 = N3.frac (9035130386814614939246351263469160763645249898959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanH3_exact : hsum (-q11EdgeS001G015082F00AtanDown ^ 2) 3 3 = q11EdgeS001G015082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge8 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (-340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F00AtanH3 = N3.frac (9035130386814614939246351263469160763645249898959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e306ef0887f2341c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F00AtanH4 = N3.frac (3321483734475097717053215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e298d0b6c12376f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-340252162792501487641 : Int) * (3321483734475097717053215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1130142024335266734135519851834345782261815815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH4) = N3.frac (-1130142024335266734135519851834345782261815815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1130142024335266734135519851834345782261815815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035130386814614939246351263469160763645249898959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH4)) = N3.frac (9035130386814614939246351263469160763645249898959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035130386814614939246351263469160763645249898959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035130386814614939246351263469160763645249898959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH4)) = q11EdgeS001G015082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F00AtanDown ^ 2) 3 2 q11EdgeS001G015082F00AtanH4 q11EdgeS001G015082F00AtanH3 q11EdgeS001G015082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37d17d0aea51ddfc : q11EdgeS001G015082F00AtanH2 = N3.frac (19116269760027313202274857971338713905285291985241982883739186086185319917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanH2_exact : hsum (-q11EdgeS001G015082F00AtanDown ^ 2) 2 4 = q11EdgeS001G015082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge8 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (-340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F00AtanH2 = N3.frac (19116269760027313202274857971338713905285291985241982883739186086185319917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37d17d0aea51ddfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F00AtanH3 = N3.frac (9035130386814614939246351263469160763645249898959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e306ef0887f2341c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-340252162792501487641 : Int) * (9035130386814614939246351263469160763645249898959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3074222655225923298857055778640129781836417122865729434266212437265719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH3) = N3.frac (-3074222655225923298857055778640129781836417122865729434266212437265719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3074222655225923298857055778640129781836417122865729434266212437265719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19116269760027313202274857971338713905285291985241982883739186086185319917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH3)) = N3.frac (19116269760027313202274857971338713905285291985241982883739186086185319917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19116269760027313202274857971338713905285291985241982883739186086185319917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19116269760027313202274857971338713905285291985241982883739186086185319917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH3)) = q11EdgeS001G015082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F00AtanDown ^ 2) 2 3 q11EdgeS001G015082F00AtanH3 q11EdgeS001G015082F00AtanH2 q11EdgeS001G015082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dbe7f466862d7638 : q11EdgeS001G015082F00AtanH1 = N3.frac (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanH1_exact : hsum (-q11EdgeS001G015082F00AtanDown ^ 2) 1 5 = q11EdgeS001G015082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge8 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (-340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F00AtanH1 = N3.frac (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dbe7f466862d7638
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F00AtanH2 = N3.frac (19116269760027313202274857971338713905285291985241982883739186086185319917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37d17d0aea51ddfc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-340252162792501487641 : Int) * (19116269760027313202274857971338713905285291985241982883739186086185319917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6504352130374186719093471532585995928230701935014143440180578362676837556369305027038006645797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH2) = N3.frac (-6504352130374186719093471532585995928230701935014143440180578362676837556369305027038006645797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6504352130374186719093471532585995928230701935014143440180578362676837556369305027038006645797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH2)) = N3.frac (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH2)) = q11EdgeS001G015082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F00AtanDown ^ 2) 1 4 q11EdgeS001G015082F00AtanH2 q11EdgeS001G015082F00AtanH1 q11EdgeS001G015082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_726d1323f182231d : q11EdgeS001G015082F00AtanH0 = N3.frac (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanH0_exact : hsum (-q11EdgeS001G015082F00AtanDown ^ 2) 0 6 = q11EdgeS001G015082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge8 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (-340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F00AtanH0 = N3.frac (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_726d1323f182231d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F00AtanH1 = N3.frac (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dbe7f466862d7638
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-340252162792501487641 : Int) * (9630468407590919349086570866849572958626940092291290345969323550678978565868005051521872971525083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3276787704387668059789794383725740134423210418524006841866423759284189507051794894483985378626761108963703510045999203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH1) = N3.frac (-3276787704387668059789794383725740134423210418524006841866423759284189507051794894483985378626761108963703510045999203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3276787704387668059789794383725740134423210418524006841866423759284189507051794894483985378626761108963703510045999203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH1)) = N3.frac (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F00AtanDown ^ 2)) * q11EdgeS001G015082F00AtanH1)) = q11EdgeS001G015082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F00AtanDown ^ 2) 0 5 q11EdgeS001G015082F00AtanH1 q11EdgeS001G015082F00AtanH0 q11EdgeS001G015082F00AtanH1_exact hBridge33
theorem q11EdgeS001G015082F00AtanP0_exact : (q11EdgeS001G015082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6008781376d003f : q11EdgeS001G015082F00AtanP1 = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanP1_exact : (q11EdgeS001G015082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G015082F00AtanP1 = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f6008781376d003f
  have hBridge2 : q11EdgeS001G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge10 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (340252162792501487641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00AtanP0 * (q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340252162792501487641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (340252162792501487641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F00AtanP0 * (q11EdgeS001G015082F00AtanDown ^ 2)) = q11EdgeS001G015082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00AtanDown ^ 2) 0 q11EdgeS001G015082F00AtanP0 q11EdgeS001G015082F00AtanP1 q11EdgeS001G015082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_151ffa33016a448c : q11EdgeS001G015082F00AtanP2 = N3.frac (115771534284974933744191667597198075744881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanP2_exact : (q11EdgeS001G015082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G015082F00AtanP2 = N3.frac (115771534284974933744191667597198075744881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_151ffa33016a448c
  have hBridge2 : q11EdgeS001G015082F00AtanP1 = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f6008781376d003f
  have hBridge3 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge10 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (340252162792501487641 : Int) * (340252162792501487641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (115771534284974933744191667597198075744881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00AtanP1 * (q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (115771534284974933744191667597198075744881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115771534284974933744191667597198075744881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (115771534284974933744191667597198075744881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F00AtanP1 * (q11EdgeS001G015082F00AtanDown ^ 2)) = q11EdgeS001G015082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00AtanDown ^ 2) 1 q11EdgeS001G015082F00AtanP1 q11EdgeS001G015082F00AtanP2 q11EdgeS001G015082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e731a4a4fe9a4cb1 : q11EdgeS001G015082F00AtanP3 = N3.frac (39391514930268958469591640068999297128251571673882791690515721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanP3_exact : (q11EdgeS001G015082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G015082F00AtanP3 = N3.frac (39391514930268958469591640068999297128251571673882791690515721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e731a4a4fe9a4cb1
  have hBridge2 : q11EdgeS001G015082F00AtanP2 = N3.frac (115771534284974933744191667597198075744881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_151ffa33016a448c
  have hBridge3 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge10 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115771534284974933744191667597198075744881 : Int) * (340252162792501487641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (39391514930268958469591640068999297128251571673882791690515721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00AtanP2 * (q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (39391514930268958469591640068999297128251571673882791690515721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39391514930268958469591640068999297128251571673882791690515721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (39391514930268958469591640068999297128251571673882791690515721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F00AtanP2 * (q11EdgeS001G015082F00AtanDown ^ 2)) = q11EdgeS001G015082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00AtanDown ^ 2) 2 q11EdgeS001G015082F00AtanP2 q11EdgeS001G015082F00AtanP3 q11EdgeS001G015082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8d8acc8e4e446595 : q11EdgeS001G015082F00AtanP4 = N3.frac (13403048150697126543437578757997861440826955402259328528142057886642624162997704161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanP4_exact : (q11EdgeS001G015082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G015082F00AtanP4 = N3.frac (13403048150697126543437578757997861440826955402259328528142057886642624162997704161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8d8acc8e4e446595
  have hBridge2 : q11EdgeS001G015082F00AtanP3 = N3.frac (39391514930268958469591640068999297128251571673882791690515721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e731a4a4fe9a4cb1
  have hBridge3 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge10 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39391514930268958469591640068999297128251571673882791690515721 : Int) * (340252162792501487641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13403048150697126543437578757997861440826955402259328528142057886642624162997704161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00AtanP3 * (q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (13403048150697126543437578757997861440826955402259328528142057886642624162997704161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13403048150697126543437578757997861440826955402259328528142057886642624162997704161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13403048150697126543437578757997861440826955402259328528142057886642624162997704161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F00AtanP3 * (q11EdgeS001G015082F00AtanDown ^ 2)) = q11EdgeS001G015082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00AtanDown ^ 2) 3 q11EdgeS001G015082F00AtanP3 q11EdgeS001G015082F00AtanP4 q11EdgeS001G015082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d0d0ef4d4b3d758c : q11EdgeS001G015082F00AtanP5 = N3.frac (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanP5_exact : (q11EdgeS001G015082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G015082F00AtanP5 = N3.frac (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d0d0ef4d4b3d758c
  have hBridge2 : q11EdgeS001G015082F00AtanP4 = N3.frac (13403048150697126543437578757997861440826955402259328528142057886642624162997704161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8d8acc8e4e446595
  have hBridge3 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge10 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13403048150697126543437578757997861440826955402259328528142057886642624162997704161 : Int) * (340252162792501487641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00AtanP4 * (q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F00AtanP4 * (q11EdgeS001G015082F00AtanDown ^ 2)) = q11EdgeS001G015082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00AtanDown ^ 2) 4 q11EdgeS001G015082F00AtanP4 q11EdgeS001G015082F00AtanP5 q11EdgeS001G015082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_78f27bae5a72c498 : q11EdgeS001G015082F00AtanP6 = N3.frac (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanP6_exact : (q11EdgeS001G015082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G015082F00AtanP6 = N3.frac (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_78f27bae5a72c498
  have hBridge2 : q11EdgeS001G015082F00AtanP5 = N3.frac (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d0d0ef4d4b3d758c
  have hBridge3 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18445925371 : Int) * (18445925371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (340252162792501487641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F00AtanDown ^ 2) = (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanDown) := pow_two q11EdgeS001G015082F00AtanDown
  have hBridge10 : (q11EdgeS001G015082F00AtanDown ^ 2) = N3.frac (340252162792501487641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4560416121286734711943649821352356518354212962048270065911892470081635601756825433912379095660115774201 : Int) * (340252162792501487641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F00AtanP5 * (q11EdgeS001G015082F00AtanDown ^ 2)) = N3.frac (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F00AtanP5 * (q11EdgeS001G015082F00AtanDown ^ 2)) = q11EdgeS001G015082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F00AtanDown ^ 2) 5 q11EdgeS001G015082F00AtanP5 q11EdgeS001G015082F00AtanP6 q11EdgeS001G015082F00AtanP5_exact hBridge19
def q11EdgeS001G015082F00AtanSeries : QI := ⟨((633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Rat) / (45045 * 2 ^ 507)), ((633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G015082F00AtanShifted : QI := ⟨((633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Rat) / (45045 * 2 ^ 507)), ((633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G015082F00AtanPositive : QI := ⟨((553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721 : Rat) / (859165191650390625 * 2 ^ 507)), ((553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G015082F00AtanValue : QI := ⟨((1690230810373 : Rat) / 1099511627776), ((1690230810375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b5f17cda5122a993 : q11EdgeS001G015082F00AtanSeries.lo = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84b6308809be27b6 : q11EdgeS001G015082F00AtanSeries.hi = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanSeries_exact : atser q11EdgeS001G015082F00AtanRatio = q11EdgeS001G015082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082F00AtanRatio q11EdgeS001G015082F00AtanDown q11EdgeS001G015082F00AtanUp q11EdgeS001G015082F00AtanH0 q11EdgeS001G015082F00AtanP6 q11EdgeS001G015082F00AtanSeries
    q11EdgeS001G015082F00AtanDown_exact q11EdgeS001G015082F00AtanUp_exact q11EdgeS001G015082F00AtanH0_exact q11EdgeS001G015082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F00AtanDown = N3.frac (18445925371) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082F00AtanUp = N3.frac (36891850743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082F00AtanH0 = N3.frac (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_726d1323f182231d
  have hBridge7 : q11EdgeS001G015082F00AtanP6 = N3.frac (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_78f27bae5a72c498
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18445925371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18445925371 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18445925371 : Int) * (8734512106408052042055210138224122057280059770199893446242347121566247070540169630292743699304652131396314119620393516957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (161116158466898938841234559671404749940582969767526644261538335384287658095731341658060611160204077808852496274991345663441045016047 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanH0) = N3.frac (161116158466898938841234559671404749940582969767526644261538335384287658095731341658060611160204077808852496274991345663441045016047) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18445925371 : Int) * (1551691448501602268041010420220709163149720069382064931689383016142500735767253151252027495363064973498386070526582948149841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28622384657879445210208816578824550572155599699362511815818572068799456873275342053659474391907145050975322245879291733213129611516011 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanP6) = N3.frac (28622384657879445210208816578824550572155599699362511815818572068799456873275342053659474391907145050975322245879291733213129611516011) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28622384657879445210208816578824550572155599699362511815818572068799456873275342053659474391907145050975322245879291733213129611516011 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (28622384657879445210208816578824550572155599699362511815818572068799456873275342053659474391907145050975322245879291733213129611516011 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanP6) / (13 : Rat)) = N3.frac (28622384657879445210208816578824550572155599699362511815818572068799456873275342053659474391907145050975322245879291733213129611516011) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((161116158466898938841234559671404749940582969767526644261538335384287658095731341658060611160204077808852496274991345663441045016047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (28622384657879445210208816578824550572155599699362511815818572068799456873275342053659474391907145050975322245879291733213129611516011 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanH0) - ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanP6) / (13 : Rat))) = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((161116158466898938841234559671404749940582969767526644261538335384287658095731341658060611160204077808852496274991345663441045016047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (28622384657879445210208816578824550572155599699362511815818572068799456873275342053659474391907145050975322245879291733213129611516011 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (633026822765207895601608953850291045466474145832575765354024996540463311425478150283546868786996858245277528199336730570674814788965335648627509325300498499 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanH0) + ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanP6) / (13 : Rat))) = N3.frac (633026822765207895601608953850291045466474145832575765354024996540463311425478150283546868786996858245277528199336730570674814788965335648627509325300498499) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36891850743 : Int) * 549755813888 - (18445925371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G015082F00AtanUp - q11EdgeS001G015082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((633026822765207895601608953850291045466474145832575765354024996540463311425478150283546868786996858245277528199336730570674814788965335648627509325300498499 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanH0) + ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F00AtanUp - q11EdgeS001G015082F00AtanDown)) = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082F00AtanSeries.lo = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5f17cda5122a993
  have hBridge52 : q11EdgeS001G015082F00AtanSeries.hi = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84b6308809be27b6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanH0) - ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanP6) / (13 : Rat))) = q11EdgeS001G015082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanH0) + ((q11EdgeS001G015082F00AtanDown * q11EdgeS001G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F00AtanUp - q11EdgeS001G015082F00AtanDown)) = q11EdgeS001G015082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a793955d849473b2 : q11EdgeS001G015082F00AtanShifted.lo = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5896722983020686 : q11EdgeS001G015082F00AtanShifted.hi = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanShifted_exact : atanS q11EdgeS001G015082F00AtanReduced = q11EdgeS001G015082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082F00AtanReduced q11EdgeS001G015082F00AtanRatio q11EdgeS001G015082F00AtanIndex q11EdgeS001G015082F00AtanSeries q11EdgeS001G015082F00AtanShifted
    q11EdgeS001G015082F00AtanIndex_exact q11EdgeS001G015082F00AtanRatio_exact q11EdgeS001G015082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F00AtanSeries.lo = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5f17cda5122a993
  have hBridge5 : q11EdgeS001G015082F00AtanSeries.hi = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84b6308809be27b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082F00AtanSeries.lo) = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082F00AtanSeries.hi) = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082F00AtanShifted.lo = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a793955d849473b2
  have hBridge17 : q11EdgeS001G015082F00AtanShifted.hi = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5896722983020686
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082F00AtanSeries.lo) = q11EdgeS001G015082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082F00AtanSeries.hi) = q11EdgeS001G015082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d0786e480ee9a333 : q11EdgeS001G015082F00AtanPositive.lo = N3.frac (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b3f62d0479a7a18 : q11EdgeS001G015082F00AtanPositive.hi = N3.frac (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F00AtanPositive_exact : atanP q11EdgeS001G015082F00AtanMagnitude = q11EdgeS001G015082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082F00AtanMagnitude q11EdgeS001G015082F00AtanReduced q11EdgeS001G015082F00AtanShifted q11EdgeS001G015082F00AtanPositive
    q11EdgeS001G015082F00AtanReduced_exact q11EdgeS001G015082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F00AtanMagnitude = N3.frac (4845057692023066512647) (162565943550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt7 : (1 : Int) * 162565943550000000000 < (4845057692023066512647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4682491748473066512646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082F00AtanShifted.lo = N3.frac (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a793955d849473b2
  have hBridge24 : q11EdgeS001G015082F00AtanShifted.hi = N3.frac (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5896722983020686
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (633026822782373320827314992676290074667650070666858675917543505511465597222148666637933629328783868549537171246320910760172344247989438927982189600156680259 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F00AtanShifted.hi) = N3.frac (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (633026822765207895403255828171186490159727046941321629888986690623881104541855445846766632655198737813417370663420215367415831625021843937460521117494542269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F00AtanShifted.lo) = N3.frac (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082F00AtanPositive.lo = N3.frac (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0786e480ee9a333
  have hBridge46 : q11EdgeS001G015082F00AtanPositive.hi = N3.frac (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b3f62d0479a7a18
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F00AtanShifted.hi) = q11EdgeS001G015082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F00AtanShifted.lo) = q11EdgeS001G015082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082F00AtanValue_exact : atanI q11EdgeS001G015082F00AtanArgument = q11EdgeS001G015082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082F00AtanArgument q11EdgeS001G015082F00AtanMagnitude q11EdgeS001G015082F00AtanPositive q11EdgeS001G015082F00AtanValue
    q11EdgeS001G015082F00AtanMagnitude_exact q11EdgeS001G015082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F00AtanArgument = N3.frac (4845057692023066512647) (162565943550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt7 : (0 : Int) * 162565943550000000000 ≤ (4845057692023066512647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845057692023066512647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F00AtanPositive.lo = N3.frac (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0786e480ee9a333
  have hBridge10 : q11EdgeS001G015082F00AtanPositive.hi = N3.frac (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b3f62d0479a7a18
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1690230810373 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100837644617786232176287112532523001735509388809029392536271001910730286833294955635417918988581509539438345630162206057501330927846242104672030863617105742201263275114496 rfl
  have hInt13 : (553389179032269721022378632564381026271858671782798906673027379467572867586789502119084968256513060404842551537150021554659291296777108062612736483239563908475126214163721 : Int) * 1099511627776 < ((1690230810373 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 259147413811612475183928048340521929445151355732010288719282854719861380303054080801879203347405679813251328897489022943011831477206022373079882039858094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G015082F00AtanPositive.lo) = N3.frac (1690230810373) 1099511627776 := root129_rdn_cert (1690230810373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1690230810375 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100837650756591562261875089751778138641000003616960489639706315078272587105002286533488305542053914194071673290906835678232779820224782320901109871626047210190240871350271 rfl
  have hInt17 : (553389179032597125531320799611157223309558547935933072178779560427361205273010608285614372299012148931452708882360015320651036190086590613531929578030445233419732946649847 : Int) * 1099511627776 ≤ (1690230810375 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259147407672807145098340071121266792539660740924079191615847541552319080031346749903808816793933275158618001236744393322280382584827482156850803031849152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G015082F00AtanPositive.hi) = N3.frac (1690230810375) 1099511627776 := root129_rup_cert (1690230810375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082F00AtanValue.lo = N3.frac (1690230810373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082F00AtanValue.hi = N3.frac (1690230810375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690230810373 : Int) * 1099511627776 = (1690230810373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082F00AtanPositive.lo) = q11EdgeS001G015082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690230810375 : Int) * 1099511627776 = (1690230810375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082F00AtanPositive.hi) = q11EdgeS001G015082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082F00 : EV := ⟨⟨((187384605779 : Rat) / 549755813888), ((187384605781 : Rat) / 549755813888)⟩, ⟨((1171951338499 : Rat) / 1099511627776), ((292987834625 : Rat) / 274877906944)⟩, ⟨((1690230810373 : Rat) / 1099511627776), ((1690230810375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082F00AtU_exact : edge q11EdgeS001G015082F00U q11EdgeS001G015082Y = q11EdgeS001G015082F00 := by
  refine q11Edge082_exact q11EdgeS001G015082F00U q11EdgeS001G015082Y q11EdgeS001G015082F00LogArgument q11EdgeS001G015082F00AtanArgument q11EdgeS001G015082F00LogValue q11EdgeS001G015082F00AtanValue q11EdgeS001G015082F00
    q11EdgeS001G015082F00LogArgument_exact q11EdgeS001G015082F00AtanArgument_exact q11EdgeS001G015082F00LogValue_exact q11EdgeS001G015082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F00U = N3.frac (14535173076069199537941) (5009071115120639045000) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (5009071115120639045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009071115120639044999 rfl
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (14535173076069199537941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14535173076069199537941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082F00LogValue.lo = N3.frac (1171951338499) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G015082F00LogValue.hi = N3.frac (292987834625) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1171951338499 : Int) * (1099511627776 : Int) = (1171951338499 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.lo) = N3.frac (1171951338499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (292987834625 : Int) * (274877906944 : Int) = (292987834625 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.hi) = N3.frac (292987834625) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082F00AtanValue.lo = N3.frac (1690230810373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082F00AtanValue.hi = N3.frac (1690230810375) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1171951338499 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72439710723 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.lo) - (1 : Rat)) = N3.frac (72439710723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14535173076069199537941 : Int) * (72439710723 : Int) * (5507531935432037322981292113920000 : Int) = (1052923732939190888458611303041343 : Int) * 5009071115120639045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.lo) - (1 : Rat))) = N3.frac (1052923732939190888458611303041343) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1690230810373 : Int) * (8605518649112558317158268928 : Int) = (1288002967994849402081953125 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.lo) = N3.frac (1288002967994849402081953125) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1052923732939190888458611303041343 : Int) * 8605518649112558317158268928 + (1288002967994849402081953125 : Int) * 5507531935432037322981292113920000) * (5507531935432037322981292113920000 : Int) = (1877245632455894505791061303041343 : Int) * 5507531935432037322981292113920000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.lo)) = N3.frac (1877245632455894505791061303041343) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((292987834625 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18109927681 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.hi) - (1 : Rat)) = N3.frac (18109927681) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14535173076069199537941 : Int) * (18109927681 : Int) * (1376882983858009330745323028480000 : Int) = (263230933238431515383670125644821 : Int) * 5009071115120639045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.hi) - (1 : Rat))) = N3.frac (263230933238431515383670125644821) (1376882983858009330745323028480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1690230810375 : Int) * (8605518649112558317158268928 : Int) = (1288002967996373457802734375 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.hi) = N3.frac (1288002967996373457802734375) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((263230933238431515383670125644821 : Int) * 8605518649112558317158268928 + (1288002967996373457802734375 : Int) * 1376882983858009330745323028480000) * (1376882983858009330745323028480000 : Int) = (469311408117851268632107625644821 : Int) * 1376882983858009330745323028480000 * 8605518649112558317158268928 := rfl
  have hBridge77 : ((q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.hi)) = N3.frac (469311408117851268632107625644821) (1376882983858009330745323028480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5507531935432037322981292113920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (374769211558 : Int) * 5507531935432037322981292113920000 ≤ (1877245632455894505791061303041343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4596792961137032339709144667783168 rfl
  have hInt80 : (1877245632455894505791061303041343 : Int) * 1099511627776 < ((374769211558 : Int)+1) * 5507531935432037322981292113920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910738974295004983272147446136831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.lo))) = N3.frac (374769211558) 1099511627776 := root129_rdn_cert (374769211558 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376882983858009330745323028480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((374769211562 : Int)-1) * 1376882983858009330745323028480000 < (469311408117851268632107625644821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282061958749316498653231076868095 rfl
  have hInt84 : (469311408117851268632107625644821 : Int) * 1099511627776 ≤ (374769211562 : Int) * 1376882983858009330745323028480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94821025108692832092091951611904 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.hi))) = N3.frac (374769211562) 1099511627776 := root129_rup_cert (374769211562 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082F00.g.lo = N3.frac (187384605779) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (374769211558 : Int) * 549755813888 = (187384605779 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.lo))) = q11EdgeS001G015082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082F00.g.hi = N3.frac (187384605781) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (374769211562 : Int) * 549755813888 = (187384605781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F00AtanValue.hi))) = q11EdgeS001G015082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082F00.l.lo = N3.frac (1171951338499) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1171951338499 : Int) * 1099511627776 = (1171951338499 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.lo) = q11EdgeS001G015082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082F00.l.hi = N3.frac (292987834625) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (292987834625 : Int) * 274877906944 = (292987834625 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F00LogValue.hi) = q11EdgeS001G015082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082F00.a.lo = N3.frac (1690230810373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690230810373 : Int) * 1099511627776 = (1690230810373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082F00AtanValue.lo = q11EdgeS001G015082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082F00.a.hi = N3.frac (1690230810375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690230810375 : Int) * 1099511627776 = (1690230810375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082F00AtanValue.hi = q11EdgeS001G015082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082F00_exact : edge (q11EdgeS001G015082X + frequencyEdge 0) q11EdgeS001G015082Y = q11EdgeS001G015082F00 := by
  rw [q11EdgeS001G015082F00U_exact]
  exact q11EdgeS001G015082F00AtU_exact

end Li2Lean.P0.Q11Data
end
