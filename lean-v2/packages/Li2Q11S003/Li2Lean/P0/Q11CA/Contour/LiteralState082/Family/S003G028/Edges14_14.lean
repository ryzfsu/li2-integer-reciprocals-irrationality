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
def q11EdgeS003G028082E0U : Rat := ((480342292776660667441 : Rat) / 206243057412379045000)
def q11EdgeS003G028082E0LogArgument : Rat := ((237276561705190584789821221893899597488481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082E0AtanArgument : Rat := ((480342292776660667441 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082E0U_exact : q11EdgeS003G028082X = q11EdgeS003G028082E0U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082E0U = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480342292776660667441 : Int) * 206243057412379045000 = (480342292776660667441 : Int) * 206243057412379045000 := rfl
  have hBridge6 : q11EdgeS003G028082X = q11EdgeS003G028082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G028082E0LogArgument_exact : q11EdgeS003G028082E0U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082E0LogArgument := by
  have hBridge1 : q11EdgeS003G028082E0U = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480342292776660667441 : Int) * (480342292776660667441 : Int) * (42536198730805878937137606755112025000000 : Int) = (230728718229939194812921221893899597488481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082E0U * q11EdgeS003G028082E0U) = N3.frac (230728718229939194812921221893899597488481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0U ^ 2) = (q11EdgeS003G028082E0U * q11EdgeS003G028082E0U) := pow_two q11EdgeS003G028082E0U
  have hBridge8 : (q11EdgeS003G028082E0U ^ 2) = N3.frac (230728718229939194812921221893899597488481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((230728718229939194812921221893899597488481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (237276561705190584789821221893899597488481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082E0U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (237276561705190584789821221893899597488481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082E0LogArgument = N3.frac (237276561705190584789821221893899597488481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237276561705190584789821221893899597488481 : Int) * 42536198730805878937137606755112025000000 = (237276561705190584789821221893899597488481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082E0U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082E0AtanArgument_exact : q11EdgeS003G028082E0U / q11EdgeS003G028082Y = q11EdgeS003G028082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G028082E0U = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (480342292776660667441 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (480342292776660667441 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082E0U / q11EdgeS003G028082Y) = N3.frac (480342292776660667441) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082E0AtanArgument = N3.frac (480342292776660667441) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (480342292776660667441 : Int) * 80918746130000000000 = (480342292776660667441 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082E0U / q11EdgeS003G028082Y) = q11EdgeS003G028082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082E0LogK : Int := 3
def q11EdgeS003G028082E0LogDown : Rat := ((383332823539 : Rat) / 549755813888)
def q11EdgeS003G028082E0LogUp : Rat := ((766665647079 : Rat) / 1099511627776)
def q11EdgeS003G028082E0LogY : Rat := ((-166422990349 : Rat) / 933088637427)
theorem q11EdgeS003G028082E0LogK_exact : logRed q11EdgeS003G028082E0LogArgument = q11EdgeS003G028082E0LogK := by
  have hBridge1 : q11EdgeS003G028082E0LogArgument = N3.frac (237276561705190584789821221893899597488481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1191980855636648989995494928790700610079 : Int) * 237276561705190584789821221893899597488481 + (6649139497249965314049371523291447927315 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082E0LogArgument.num = (237276561705190584789821221893899597488481 : Int) ∧ q11EdgeS003G028082E0LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (-1191980855636648989995494928790700610079) (6649139497249965314049371523291447927315) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 237276561705190584789821221893899597488481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (237276561705190584789821221893899597488481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 237276561705190584789821221893899597488481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (340289589846447031497100854040896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237276561705190584789821221893899597488481 : Int) * 1 * (340289589846447031497100854040896200000000 : Int) = (237276561705190584789821221893899597488481 : Int) * 42536198730805878937137606755112025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082E0LogArgument / pow2z (3 : Int)) = N3.frac (237276561705190584789821221893899597488481) (340289589846447031497100854040896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (340289589846447031497100854040896200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340289589846447031497100854040896199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (237276561705190584789821221893899597488481 : Int) * 3 ≤ (4 : Int) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649328674270216371618939750481886007534557 rfl
  have hBridge42 : (q11EdgeS003G028082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (340289589846447031497100854040896200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340289589846447031497100854040896199999999 rfl
  have hInt45 : (2 : Int) * 340289589846447031497100854040896200000000 ≤ (237276561705190584789821221893899597488481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31250505422677691375261957599906392465443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G028082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 237276561705190584789821221893899597488481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G028082E0LogDown_exact : rdn (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK) = q11EdgeS003G028082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogArgument = N3.frac (237276561705190584789821221893899597488481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (340289589846447031497100854040896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (237276561705190584789821221893899597488481 : Int) * 1 * (340289589846447031497100854040896200000000 : Int) = (237276561705190584789821221893899597488481 : Int) * 42536198730805878937137606755112025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK) = N3.frac (237276561705190584789821221893899597488481) (340289589846447031497100854040896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (340289589846447031497100854040896200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (766665647078 : Int) * 340289589846447031497100854040896200000000 ≤ (237276561705190584789821221893899597488481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33074048588605176300719750839642119648256 rfl
  have hInt18 : (237276561705190584789821221893899597488481 : Int) * 1099511627776 < ((766665647078 : Int)+1) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307215541257841855196381103201254080351743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK)) = N3.frac (766665647078) 1099511627776 := root129_rdn_cert (766665647078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082E0LogDown = N3.frac (383332823539) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (766665647078 : Int) * 549755813888 = (383332823539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK)) = q11EdgeS003G028082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082E0LogUp_exact : rup (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK) = q11EdgeS003G028082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogArgument = N3.frac (237276561705190584789821221893899597488481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (340289589846447031497100854040896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (237276561705190584789821221893899597488481 : Int) * 1 * (340289589846447031497100854040896200000000 : Int) = (237276561705190584789821221893899597488481 : Int) * 42536198730805878937137606755112025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK) = N3.frac (237276561705190584789821221893899597488481) (340289589846447031497100854040896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (340289589846447031497100854040896200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((766665647079 : Int)-1) * 340289589846447031497100854040896200000000 < (237276561705190584789821221893899597488481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33074048588605176300719750839642119648255 rfl
  have hInt18 : (237276561705190584789821221893899597488481 : Int) * 1099511627776 ≤ (766665647079 : Int) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307215541257841855196381103201254080351744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK)) = N3.frac (766665647079) 1099511627776 := root129_rup_cert (766665647079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082E0LogUp = N3.frac (766665647079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (766665647079 : Int) * 1099511627776 = (766665647079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082E0LogArgument / pow2z q11EdgeS003G028082E0LogK)) = q11EdgeS003G028082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082E0LogY_exact : logCoordinate q11EdgeS003G028082E0LogDown = q11EdgeS003G028082E0LogY := by
  have hBridge1 : q11EdgeS003G028082E0LogDown = N3.frac (383332823539) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((383332823539 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-166422990349 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082E0LogDown - (1 : Rat)) = N3.frac (-166422990349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((383332823539 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (933088637427 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082E0LogDown + (1 : Rat)) = N3.frac (933088637427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-166422990349 : Int) * 549755813888 * (933088637427 : Int) = (-166422990349 : Int) * 549755813888 * (933088637427 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082E0LogDown - (1 : Rat)) / (q11EdgeS003G028082E0LogDown + (1 : Rat))) = N3.frac (-166422990349) (933088637427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082E0LogDown = ((q11EdgeS003G028082E0LogDown - (1 : Rat)) / (q11EdgeS003G028082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082E0LogDown = N3.frac (-166422990349) (933088637427) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt23 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-166422990349 : Int) * 933088637427 = (-166422990349 : Int) * 933088637427 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082E0LogDown = q11EdgeS003G028082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082E0LogH0 : Rat := ((280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916 : Rat) / 277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805)
def q11EdgeS003G028082E0LogH1 : Rat := ((108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311 : Rat) / 319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045)
def q11EdgeS003G028082E0LogH2 : Rat := ((75040809861364984171958722853836726631714693849418604262285407812886496 : Rat) / 366661153392930119673710202348001787243015202816859244393538865822639605)
def q11EdgeS003G028082E0LogH3 : Rat := ((86364746719107304625294185318119190685484593005 : Rat) / 589585961580189719338356949200322249602157759743)
def q11EdgeS003G028082E0LogH4 : Rat := ((11028583573175600719708 : Rat) / 96739378366152829464481)
def q11EdgeS003G028082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082E0LogP1 : Rat := ((27696611716703347141801 : Rat) / 870654405295375465180329)
def q11EdgeS003G028082E0LogP2 : Rat := ((767102300585829130032536077082911636001523601 : Rat) / 758039093460243924863601791828985749488488548241)
def q11EdgeS003G028082E0LogP3 : Rat := ((21246134566315567957019240660219400141024208878187825832844595145401 : Rat) / 659990076107274215412678364226403217037427365070346639908369958480751289)
def q11EdgeS003G028082E0LogP4 : Rat := ((588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201 : Rat) / 574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081)
def q11EdgeS003G028082E0LogP5 : Rat := ((16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001 : Rat) / 500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649)
def q11EdgeS003G028082E0LogP6 : Rat := ((451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801 : Rat) / 435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521)
theorem q11EdgeS003G028082E0LogH6_exact : hsum (q11EdgeS003G028082E0LogY ^ 2) 6 0 = q11EdgeS003G028082E0LogH6 := by
  have hBridge1 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt2 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge6 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge8 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082E0LogH5_exact : hsum (q11EdgeS003G028082E0LogY ^ 2) 5 1 = q11EdgeS003G028082E0LogH5 := by
  have hBridge1 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt2 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge6 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge8 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27696611716703347141801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 870654405295375465180329 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH6)) = q11EdgeS003G028082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 5 0 q11EdgeS003G028082E0LogH6 q11EdgeS003G028082E0LogH5 q11EdgeS003G028082E0LogH6_exact hBridge32
theorem q11EdgeS003G028082E0LogH4_exact : hsum (q11EdgeS003G028082E0LogY ^ 2) 4 2 = q11EdgeS003G028082E0LogH4 := by
  have hBridge1 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt2 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge6 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge8 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogH4 = N3.frac (11028583573175600719708) (96739378366152829464481) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27696611716703347141801 : Int) * (1 : Int) * (870654405295375465180329 : Int) = (2517873792427577012891 : Int) * 870654405295375465180329 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH5) = N3.frac (2517873792427577012891) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96739378366152829464481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 870654405295375465180329 + (2517873792427577012891 : Int) * 9) * (96739378366152829464481 : Int) = (11028583573175600719708 : Int) * 9 * 870654405295375465180329 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH5)) = N3.frac (11028583573175600719708) (96739378366152829464481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96739378366152829464481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96739378366152829464481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11028583573175600719708 : Int) * 96739378366152829464481 = (11028583573175600719708 : Int) * 96739378366152829464481 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH5)) = q11EdgeS003G028082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 4 1 q11EdgeS003G028082E0LogH5 q11EdgeS003G028082E0LogH4 q11EdgeS003G028082E0LogH5_exact hBridge32
theorem q11EdgeS003G028082E0LogH3_exact : hsum (q11EdgeS003G028082E0LogY ^ 2) 3 3 = q11EdgeS003G028082E0LogH3 := by
  have hBridge1 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt2 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge6 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge8 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogH3 = N3.frac (86364746719107304625294185318119190685484593005) (589585961580189719338356949200322249602157759743) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E0LogH4 = N3.frac (11028583573175600719708) (96739378366152829464481) := rfl
  have hInt19 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96739378366152829464481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84226565940027102762622421314331749943165394249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27696611716703347141801 : Int) * (11028583573175600719708 : Int) * (84226565940027102762622421314331749943165394249 : Int) = (305454397011457408953109143398205820331314108 : Int) * 870654405295375465180329 * 96739378366152829464481 := rfl
  have hBridge23 : ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH4) = N3.frac (305454397011457408953109143398205820331314108) (84226565940027102762622421314331749943165394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84226565940027102762622421314331749943165394249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589585961580189719338356949200322249602157759743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84226565940027102762622421314331749943165394249 + (305454397011457408953109143398205820331314108 : Int) * 7) * (589585961580189719338356949200322249602157759743 : Int) = (86364746719107304625294185318119190685484593005 : Int) * 7 * 84226565940027102762622421314331749943165394249 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH4)) = N3.frac (86364746719107304625294185318119190685484593005) (589585961580189719338356949200322249602157759743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589585961580189719338356949200322249602157759743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589585961580189719338356949200322249602157759743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86364746719107304625294185318119190685484593005 : Int) * 589585961580189719338356949200322249602157759743 = (86364746719107304625294185318119190685484593005 : Int) * 589585961580189719338356949200322249602157759743 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH4)) = q11EdgeS003G028082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 3 2 q11EdgeS003G028082E0LogH4 q11EdgeS003G028082E0LogH3 q11EdgeS003G028082E0LogH4_exact hBridge32
theorem q11EdgeS003G028082E0LogH2_exact : hsum (q11EdgeS003G028082E0LogY ^ 2) 2 4 = q11EdgeS003G028082E0LogH2 := by
  have hBridge1 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt2 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge6 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge8 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogH2 = N3.frac (75040809861364984171958722853836726631714693849418604262285407812886496) (366661153392930119673710202348001787243015202816859244393538865822639605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E0LogH3 = N3.frac (86364746719107304625294185318119190685484593005) (589585961580189719338356949200322249602157759743) := rfl
  have hInt19 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589585961580189719338356949200322249602157759743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73332230678586023934742040469600357448603040563371848878707773164527921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27696611716703347141801 : Int) * (86364746719107304625294185318119190685484593005 : Int) * (73332230678586023934742040469600357448603040563371848878707773164527921 : Int) = (341715836555792047443336476847273836622330657209351076715526929671715 : Int) * 870654405295375465180329 * 589585961580189719338356949200322249602157759743 := rfl
  have hBridge23 : ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH3) = N3.frac (341715836555792047443336476847273836622330657209351076715526929671715) (73332230678586023934742040469600357448603040563371848878707773164527921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73332230678586023934742040469600357448603040563371848878707773164527921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366661153392930119673710202348001787243015202816859244393538865822639605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73332230678586023934742040469600357448603040563371848878707773164527921 + (341715836555792047443336476847273836622330657209351076715526929671715 : Int) * 5) * (366661153392930119673710202348001787243015202816859244393538865822639605 : Int) = (75040809861364984171958722853836726631714693849418604262285407812886496 : Int) * 5 * 73332230678586023934742040469600357448603040563371848878707773164527921 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH3)) = N3.frac (75040809861364984171958722853836726631714693849418604262285407812886496) (366661153392930119673710202348001787243015202816859244393538865822639605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366661153392930119673710202348001787243015202816859244393538865822639605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366661153392930119673710202348001787243015202816859244393538865822639605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75040809861364984171958722853836726631714693849418604262285407812886496 : Int) * 366661153392930119673710202348001787243015202816859244393538865822639605 = (75040809861364984171958722853836726631714693849418604262285407812886496 : Int) * 366661153392930119673710202348001787243015202816859244393538865822639605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH3)) = q11EdgeS003G028082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 2 3 q11EdgeS003G028082E0LogH3 q11EdgeS003G028082E0LogH2 q11EdgeS003G028082E0LogH3_exact hBridge32
theorem q11EdgeS003G028082E0LogH1_exact : hsum (q11EdgeS003G028082E0LogY ^ 2) 1 5 = q11EdgeS003G028082E0LogH1 := by
  have hBridge1 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt2 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge6 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge8 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogH1 = N3.frac (108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311) (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E0LogH2 = N3.frac (75040809861364984171958722853836726631714693849418604262285407812886496) (366661153392930119673710202348001787243015202816859244393538865822639605) := rfl
  have hInt19 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366661153392930119673710202348001787243015202816859244393538865822639605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27696611716703347141801 : Int) * (75040809861364984171958722853836726631714693849418604262285407812886496 : Int) * (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) = (2078376173637189495503649878735782010790034766402298762477863892559703218617090527577230019296 : Int) * 870654405295375465180329 * 366661153392930119673710202348001787243015202816859244393538865822639605 := rfl
  have hBridge23 : ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH2) = N3.frac (2078376173637189495503649878735782010790034766402298762477863892559703218617090527577230019296) (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 + (2078376173637189495503649878735782010790034766402298762477863892559703218617090527577230019296 : Int) * 3) * (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) = (108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311 : Int) * 3 * 319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH2)) = N3.frac (108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311) (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311 : Int) * 319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 = (108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311 : Int) * 319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH2)) = q11EdgeS003G028082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 1 4 q11EdgeS003G028082E0LogH2 q11EdgeS003G028082E0LogH1 q11EdgeS003G028082E0LogH2_exact hBridge32
theorem q11EdgeS003G028082E0LogH0_exact : hsum (q11EdgeS003G028082E0LogY ^ 2) 0 6 = q11EdgeS003G028082E0LogH0 := by
  have hBridge1 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt2 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge6 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge8 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E0LogH0 = N3.frac (280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916) (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E0LogH1 = N3.frac (108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311) (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045) := rfl
  have hInt19 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27696611716703347141801 : Int) * (108490092324383193928198866981752646629266567640207767836494852135305275548912849190651264129311 : Int) * (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) = (3004807962217739437775334330014414081553694641419146732561137064857980543752245037236657503605173504362774408717429111 : Int) * 870654405295375465180329 * 319235148452238013298085651309050593855429598621416407222050964728236716990887275989222102330045 := rfl
  have hBridge23 : ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH1) = N3.frac (3004807962217739437775334330014414081553694641419146732561137064857980543752245037236657503605173504362774408717429111) (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 + (3004807962217739437775334330014414081553694641419146732561137064857980543752245037236657503605173504362774408717429111 : Int) * 1) * (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) = (280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916 : Int) * 1 * 277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH1)) = N3.frac (280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916) (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916 : Int) * 277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 = (280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916 : Int) * 277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082E0LogY ^ 2) * q11EdgeS003G028082E0LogH1)) = q11EdgeS003G028082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 0 5 q11EdgeS003G028082E0LogH1 q11EdgeS003G028082E0LogH0 q11EdgeS003G028082E0LogH1_exact hBridge32
theorem q11EdgeS003G028082E0LogP0_exact : (q11EdgeS003G028082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082E0LogP0 := by
  have hBridge1 : q11EdgeS003G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082E0LogP1_exact : (q11EdgeS003G028082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082E0LogP1 := by
  have hBridge1 : q11EdgeS003G028082E0LogP1 = N3.frac (27696611716703347141801) (870654405295375465180329) := rfl
  have hBridge2 : q11EdgeS003G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt4 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge8 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge10 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27696611716703347141801 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 1 * 870654405295375465180329 := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogP0 * (q11EdgeS003G028082E0LogY ^ 2)) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27696611716703347141801 : Int) * 870654405295375465180329 = (27696611716703347141801 : Int) * 870654405295375465180329 := rfl
  have hBridge19 : (q11EdgeS003G028082E0LogP0 * (q11EdgeS003G028082E0LogY ^ 2)) = q11EdgeS003G028082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 0 q11EdgeS003G028082E0LogP0 q11EdgeS003G028082E0LogP1 q11EdgeS003G028082E0LogP0_exact hBridge19
theorem q11EdgeS003G028082E0LogP2_exact : (q11EdgeS003G028082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082E0LogP2 := by
  have hBridge1 : q11EdgeS003G028082E0LogP2 = N3.frac (767102300585829130032536077082911636001523601) (758039093460243924863601791828985749488488548241) := rfl
  have hBridge2 : q11EdgeS003G028082E0LogP1 = N3.frac (27696611716703347141801) (870654405295375465180329) := rfl
  have hBridge3 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt4 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge8 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge10 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge9.trans hBridge8
  have hInt11 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (758039093460243924863601791828985749488488548241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27696611716703347141801 : Int) * (27696611716703347141801 : Int) * (758039093460243924863601791828985749488488548241 : Int) = (767102300585829130032536077082911636001523601 : Int) * 870654405295375465180329 * 870654405295375465180329 := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogP1 * (q11EdgeS003G028082E0LogY ^ 2)) = N3.frac (767102300585829130032536077082911636001523601) (758039093460243924863601791828985749488488548241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (758039093460243924863601791828985749488488548241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (758039093460243924863601791828985749488488548241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (767102300585829130032536077082911636001523601 : Int) * 758039093460243924863601791828985749488488548241 = (767102300585829130032536077082911636001523601 : Int) * 758039093460243924863601791828985749488488548241 := rfl
  have hBridge19 : (q11EdgeS003G028082E0LogP1 * (q11EdgeS003G028082E0LogY ^ 2)) = q11EdgeS003G028082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 1 q11EdgeS003G028082E0LogP1 q11EdgeS003G028082E0LogP2 q11EdgeS003G028082E0LogP1_exact hBridge19
theorem q11EdgeS003G028082E0LogP3_exact : (q11EdgeS003G028082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082E0LogP3 := by
  have hBridge1 : q11EdgeS003G028082E0LogP3 = N3.frac (21246134566315567957019240660219400141024208878187825832844595145401) (659990076107274215412678364226403217037427365070346639908369958480751289) := rfl
  have hBridge2 : q11EdgeS003G028082E0LogP2 = N3.frac (767102300585829130032536077082911636001523601) (758039093460243924863601791828985749488488548241) := rfl
  have hBridge3 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt4 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge8 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge10 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge9.trans hBridge8
  have hInt11 : (758039093460243924863601791828985749488488548241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659990076107274215412678364226403217037427365070346639908369958480751289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (767102300585829130032536077082911636001523601 : Int) * (27696611716703347141801 : Int) * (659990076107274215412678364226403217037427365070346639908369958480751289 : Int) = (21246134566315567957019240660219400141024208878187825832844595145401 : Int) * 758039093460243924863601791828985749488488548241 * 870654405295375465180329 := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogP2 * (q11EdgeS003G028082E0LogY ^ 2)) = N3.frac (21246134566315567957019240660219400141024208878187825832844595145401) (659990076107274215412678364226403217037427365070346639908369958480751289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659990076107274215412678364226403217037427365070346639908369958480751289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659990076107274215412678364226403217037427365070346639908369958480751289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21246134566315567957019240660219400141024208878187825832844595145401 : Int) * 659990076107274215412678364226403217037427365070346639908369958480751289 = (21246134566315567957019240660219400141024208878187825832844595145401 : Int) * 659990076107274215412678364226403217037427365070346639908369958480751289 := rfl
  have hBridge19 : (q11EdgeS003G028082E0LogP2 * (q11EdgeS003G028082E0LogY ^ 2)) = q11EdgeS003G028082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 2 q11EdgeS003G028082E0LogP2 q11EdgeS003G028082E0LogP3 q11EdgeS003G028082E0LogP2_exact hBridge19
theorem q11EdgeS003G028082E0LogP4_exact : (q11EdgeS003G028082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082E0LogP4 := by
  have hBridge1 : q11EdgeS003G028082E0LogP4 = N3.frac (588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201) (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081) := rfl
  have hBridge2 : q11EdgeS003G028082E0LogP3 = N3.frac (21246134566315567957019240660219400141024208878187825832844595145401) (659990076107274215412678364226403217037427365070346639908369958480751289) := rfl
  have hBridge3 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt4 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge8 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge10 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge9.trans hBridge8
  have hInt11 : (659990076107274215412678364226403217037427365070346639908369958480751289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21246134566315567957019240660219400141024208878187825832844595145401 : Int) * (27696611716703347141801 : Int) * (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 : Int) = (588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201 : Int) * 659990076107274215412678364226403217037427365070346639908369958480751289 * 870654405295375465180329 := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogP3 * (q11EdgeS003G028082E0LogY ^ 2)) = N3.frac (588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201) (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201 : Int) * 574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 = (588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201 : Int) * 574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 := rfl
  have hBridge19 : (q11EdgeS003G028082E0LogP3 * (q11EdgeS003G028082E0LogY ^ 2)) = q11EdgeS003G028082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 3 q11EdgeS003G028082E0LogP3 q11EdgeS003G028082E0LogP4 q11EdgeS003G028082E0LogP3_exact hBridge19
theorem q11EdgeS003G028082E0LogP5_exact : (q11EdgeS003G028082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082E0LogP5 := by
  have hBridge1 : q11EdgeS003G028082E0LogP5 = N3.frac (16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001) (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649) := rfl
  have hBridge2 : q11EdgeS003G028082E0LogP4 = N3.frac (588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201) (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081) := rfl
  have hBridge3 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt4 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge8 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge10 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge9.trans hBridge8
  have hInt11 : (574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (588445939564071746453110768721235676810311835146008267449751687383355698503044793360007201 : Int) * (27696611716703347141801 : Int) * (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 : Int) = (16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001 : Int) * 574623267214028423936554172356291068939773277518549532999691736510826090583597096780599784194081 * 870654405295375465180329 := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogP4 * (q11EdgeS003G028082E0LogY ^ 2)) = N3.frac (16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001) (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001 : Int) * 500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 = (16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001 : Int) * 500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 := rfl
  have hBridge19 : (q11EdgeS003G028082E0LogP4 * (q11EdgeS003G028082E0LogY ^ 2)) = q11EdgeS003G028082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 4 q11EdgeS003G028082E0LogP4 q11EdgeS003G028082E0LogP5 q11EdgeS003G028082E0LogP4_exact hBridge19
theorem q11EdgeS003G028082E0LogP6_exact : (q11EdgeS003G028082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082E0LogP6 := by
  have hBridge1 : q11EdgeS003G028082E0LogP6 = N3.frac (451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801) (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521) := rfl
  have hBridge2 : q11EdgeS003G028082E0LogP5 = N3.frac (16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001) (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649) := rfl
  have hBridge3 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hInt4 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge8 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge10 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge9.trans hBridge8
  have hInt11 : (500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16297958704376779235174603008387836202987007347935835756575122038497717655263054188569816898766602644044128109001 : Int) * (27696611716703347141801 : Int) * (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 : Int) = (451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801 : Int) * 500298278985115539952352470080049399452056781283082821129330463832209376220381978250763392573695142677380104106599432649 * 870654405295375465180329 := rfl
  have hBridge15 : (q11EdgeS003G028082E0LogP5 * (q11EdgeS003G028082E0LogY ^ 2)) = N3.frac (451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801) (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801 : Int) * 435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 = (451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801 : Int) * 435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 := rfl
  have hBridge19 : (q11EdgeS003G028082E0LogP5 * (q11EdgeS003G028082E0LogY ^ 2)) = q11EdgeS003G028082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0LogY ^ 2) 5 q11EdgeS003G028082E0LogP5 q11EdgeS003G028082E0LogP6 q11EdgeS003G028082E0LogP5_exact hBridge19
def q11EdgeS003G028082E0LogPositive : QI := ⟨((1889918584325 : Rat) / 1099511627776), ((1889918585167 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082E0LogPositive_exact : logPos q11EdgeS003G028082E0LogArgument q11EdgeS003G028082E0LogK = q11EdgeS003G028082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082E0LogArgument q11EdgeS003G028082E0LogK q11EdgeS003G028082E0LogDown q11EdgeS003G028082E0LogUp q11EdgeS003G028082E0LogY q11EdgeS003G028082E0LogH0 q11EdgeS003G028082E0LogP6 q11EdgeS003G028082E0LogPositive
    q11EdgeS003G028082E0LogDown_exact q11EdgeS003G028082E0LogUp_exact q11EdgeS003G028082E0LogY_exact q11EdgeS003G028082E0LogH0_exact q11EdgeS003G028082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E0LogDown = N3.frac (383332823539) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082E0LogUp = N3.frac (766665647079) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082E0LogY = N3.frac (-166422990349) (933088637427) := rfl
  have hBridge7 : q11EdgeS003G028082E0LogH0 = N3.frac (280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916) (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805) := rfl
  have hBridge8 : q11EdgeS003G028082E0LogP6 = N3.frac (451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801) (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (383332823539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383332823538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (933088637427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933088637426 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-166422990349 : Int) * 1 < (0 : Int) * 933088637427 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166422990348 rfl
  have hBridge16 : q11EdgeS003G028082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082E0LogY) = N3.frac (166422990349) (933088637427) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-166422990349) (933088637427))
  have hInt18 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-166422990349 : Int) * (280948296287281928300193373263375191554918573132020714026633616971640967332853344065438542266769141658462832245717113916 : Int) * (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 : Int) = (-46756255601586312884945191733444444139310239999831133993322535366230367313128476350034854944115149445637373785004185245826601596684 : Int) * 933088637427 * 277943488325064188862418038933360777473364878490601567294072479906782986789101099028201884763163968154100057836999684805 := rfl
  have hBridge22 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0) = N3.frac (-46756255601586312884945191733444444139310239999831133993322535366230367313128476350034854944115149445637373785004185245826601596684) (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-46756255601586312884945191733444444139310239999831133993322535366230367313128476350034854944115149445637373785004185245826601596684 : Int) * (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 : Int) = (-93512511203172625769890383466888888278620479999662267986645070732460734626256952700069709888230298891274747570008370491653203193368 : Int) * 1 * 259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) = N3.frac (-93512511203172625769890383466888888278620479999662267986645070732460734626256952700069709888230298891274747570008370491653203193368) (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (406441187524660426076189942481113119582648653213048790299304489536989453037121156187570994058624992684798301062167179288492122010452877634486691333430846467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166422990349 : Int) * (451398234009989206915196565771817414280673342530883621108719504302114978328538890101776828610678234740234575936645548556898936331450801 : Int) * (406441187524660426076189942481113119582648653213048790299304489536989453037121156187570994058624992684798301062167179288492122010452877634486691333430846467 : Int) = (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549 : Int) * 933088637427 * 435586900560085611177615687231084801148398770097424855327762475272791127233113379837495096264916348541579142855763750222457162625873525875161521 := rfl
  have hBridge32 : ((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) = N3.frac (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549) (406441187524660426076189942481113119582648653213048790299304489536989453037121156187570994058624992684798301062167179288492122010452877634486691333430846467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (933088637427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-166422990349 : Int) * (-166422990349 : Int) * (870654405295375465180329 : Int) = (27696611716703347141801 : Int) * 933088637427 * 933088637427 := rfl
  have hBridge37 : (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) = N3.frac (27696611716703347141801) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082E0LogY ^ 2) = (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogY) := pow_two q11EdgeS003G028082E0LogY
  have hBridge39 : (q11EdgeS003G028082E0LogY ^ 2) = N3.frac (27696611716703347141801) (870654405295375465180329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 870654405295375465180329 - (27696611716703347141801 : Int) * 1) * (870654405295375465180329 : Int) = (842957793578672118038528 : Int) * 1 * 870654405295375465180329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2)) = N3.frac (842957793578672118038528) (870654405295375465180329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (406441187524660426076189942481113119582648653213048790299304489536989453037121156187570994058624992684798301062167179288492122010452877634486691333430846467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (870654405295375465180329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (393511782139377498445270722829108086835867784940259743705850586212255376380573271826247814140649306103149033271056972208915411726035920520370366034628050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (842957793578672118038528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549 : Int) * 870654405295375465180329 * (393511782139377498445270722829108086835867784940259743705850586212255376380573271826247814140649306103149033271056972208915411726035920520370366034628050944 : Int) = (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549 : Int) * 406441187524660426076189942481113119582648653213048790299304489536989453037121156187570994058624992684798301062167179288492122010452877634486691333430846467 * (842957793578672118038528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))) = N3.frac (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549) (393511782139377498445270722829108086835867784940259743705850586212255376380573271826247814140649306103149033271056972208915411726035920520370366034628050944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (393511782139377498445270722829108086835867784940259743705850586212255376380573271826247814140649306103149033271056972208915411726035920520370366034628050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549 : Int) * (196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 : Int) = (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549 : Int) * 1 * 393511782139377498445270722829108086835867784940259743705850586212255376380573271826247814140649306103149033271056972208915411726035920520370366034628050944 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2)))) = N3.frac (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549) (196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G028082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G028082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G028082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((766665647079 : Int) * 549755813888 - (383332823539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G028082E0LogUp - q11EdgeS003G028082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (766665647078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (383332823539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (766665647078 : Int) = (1 : Int) * 1099511627776 * (383332823539 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082E0LogUp - q11EdgeS003G028082E0LogDown) / q11EdgeS003G028082E0LogDown) = N3.frac (1) (766665647078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-93512511203172625769890383466888888278620479999662267986645070732460734626256952700069709888230298891274747570008370491653203193368 : Int) * 196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 - (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549 : Int) * 259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735) * (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) = (-354721950896837863332194810181323743806724272890936350711789572789172158111792274982961884331144021699502793961624098014476826968571442720613684867217968113 : Int) * 259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 * 196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) = N3.frac (-354721950896837863332194810181323743806724272890936350711789572789172158111792274982961884331144021699502793961624098014476826968571442720613684867217968113) (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-354721950896837863332194810181323743806724272890936350711789572789172158111792274982961884331144021699502793961624098014476826968571442720613684867217968113 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360) * (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 : Int) = (161265365257823878408267478056969126081077920124179998198321315297272467059793117702138971340077663387436832904737163632186128259745251209425087457282322196741549426802911 : Int) * 983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) + ((q11EdgeS003G028082E0LogK : Rat) * L2.lo)) = N3.frac (161265365257823878408267478056969126081077920124179998198321315297272467059793117702138971340077663387436832904737163632186128259745251209425087457282322196741549426802911) (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-93512511203172625769890383466888888278620479999662267986645070732460734626256952700069709888230298891274747570008370491653203193368 : Int) * 196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 + (75123043942200077352041922126881113273022634461238816110218598744218945018658771858679176775626730938518415353100469762918602558457402119991319549 : Int) * 259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735) * (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) = (-354721950145607423910194036660904522537913140160710006099401411686986170669602824796374165744352253943235484576439944483472129339385417136039663667304772623 : Int) * 259345910802941426437946637116795044306427390255592836851976737689998973118027686306373090499533939646291643330547928760525926196735 * 196755891069688749222635361414554043417933892470129871852925293106127688190286635913123907070324653051574516635528486104457705863017960260185183017314025472 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) = N3.frac (-354721950145607423910194036660904522537913140160710006099401411686986170669602824796374165744352253943235484576439944483472129339385417136039663667304772623) (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (766665647078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-354721950145607423910194036660904522537913140160710006099401411686986170669602824796374165744352253943235484576439944483472129339385417136039663667304772623 : Int) * 766665647078 + (1 : Int) * 983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360) * (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) = (-354721950144324231609746075221622457229972233917039121005805558523678659228709148561834695850416154725234906123165609284490343887086796973610764034305471503 : Int) * 983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 * 766665647078 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) + ((q11EdgeS003G028082E0LogUp - q11EdgeS003G028082E0LogDown) / q11EdgeS003G028082E0LogDown)) = N3.frac (-354721950144324231609746075221622457229972233917039121005805558523678659228709148561834695850416154725234906123165609284490343887086796973610764034305471503) (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-354721950144324231609746075221622457229972233917039121005805558523678659228709148561834695850416154725234906123165609284490343887086796973610764034305471503 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360) * (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 : Int) = (161265365329589170740478025821341629153348463164943427874115251325995749583985642213258728401423924079362334389084827370986186703865426860838984630291981583748573976788769 : Int) * 983779455348443746113176807072770217089669462350649359264626465530638440951433179565619535351623265257872583177642430522288529315089801300925915086570127360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) + ((q11EdgeS003G028082E0LogUp - q11EdgeS003G028082E0LogDown) / q11EdgeS003G028082E0LogDown)) + ((q11EdgeS003G028082E0LogK : Rat) * L2.hi)) = N3.frac (161265365329589170740478025821341629153348463164943427874115251325995749583985642213258728401423924079362334389084827370986186703865426860838984630291981583748573976788769) (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1889918584325 : Int) * 93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 ≤ (161265365257823878408267478056969126081077920124179998198321315297272467059793117702138971340077663387436832904737163632186128259745251209425087457282322196741549426802911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7646062094940703618337046782444297441505963007888999526078282569605629773361633529591924893336184793604498288733346877716037095636518640375318205397133436428437145255936 rfl
  have hInt115 : (161265365257823878408267478056969126081077920124179998198321315297272467059793117702138971340077663387436832904737163632186128259745251209425087457282322196741549426802911 : Int) * 1099511627776 < ((1889918584325 : Int)+1) * 93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86174457862453299879089635410622320246641530578713150367169938401562739610586995808254786775786822528504016800076851955967790239252874336473848196138866563571562854744063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) + ((q11EdgeS003G028082E0LogK : Rat) * L2.lo))) = N3.frac (1889918584325) 1099511627776 := root129_rdn_cert (1889918584325 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1889918585167 : Int)-1) * 93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 < (161265365329589170740478025821341629153348463164943427874115251325995749583985642213258728401423924079362334389084827370986186703865426860838984630291981583748573976788769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11362167935894491044305874621164568714731141240175487395873905061863703104627059395004794510739223680547251550098476648125515102792261713961660093033041137773044505247743 rfl
  have hInt119 : (161265365329589170740478025821341629153348463164943427874115251325995749583985642213258728401423924079362334389084827370986186703865426860838984630291981583748573976788769 : Int) * 1099511627776 ≤ (1889918585167 : Int) * 93820519957394003497426682193066617688147493586602149893248220971168369383948629337846711669123007322108515088810198833683827334889392976849166401536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82458352021499512453120807571902048973416352346426662497374315909304666279321569942841917158383783641561263538711722185558312232097131262887506308502958862226955494752256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) + ((q11EdgeS003G028082E0LogUp - q11EdgeS003G028082E0LogDown) / q11EdgeS003G028082E0LogDown)) + ((q11EdgeS003G028082E0LogK : Rat) * L2.hi))) = N3.frac (1889918585167) 1099511627776 := root129_rup_cert (1889918585167 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082E0LogPositive.lo = N3.frac (1889918584325) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G028082E0LogPositive.hi = N3.frac (1889918585167) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1889918584325 : Int) * 1099511627776 = (1889918584325 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) + ((q11EdgeS003G028082E0LogK : Rat) * L2.lo))) = q11EdgeS003G028082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1889918585167 : Int) * 1099511627776 = (1889918585167 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082E0LogY * q11EdgeS003G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082E0LogY) * q11EdgeS003G028082E0LogP6) / ((1 : Rat) - (q11EdgeS003G028082E0LogY ^ 2))))) + ((q11EdgeS003G028082E0LogUp - q11EdgeS003G028082E0LogDown) / q11EdgeS003G028082E0LogDown)) + ((q11EdgeS003G028082E0LogK : Rat) * L2.hi))) = q11EdgeS003G028082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082E0LogValue : QI := ⟨((1889918584325 : Rat) / 1099511627776), ((1889918585167 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082E0LogValue_exact : logI q11EdgeS003G028082E0LogArgument = q11EdgeS003G028082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082E0LogArgument q11EdgeS003G028082E0LogK q11EdgeS003G028082E0LogPositive q11EdgeS003G028082E0LogValue q11EdgeS003G028082E0LogK_exact q11EdgeS003G028082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E0LogArgument = N3.frac (237276561705190584789821221893899597488481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (237276561705190584789821221893899597488481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237276561705190584789821221893899597488480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082E0LogPositive.lo = N3.frac (1889918584325) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082E0LogPositive.hi = N3.frac (1889918585167) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G028082E0LogValue.lo = N3.frac (1889918584325) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082E0LogValue.hi = N3.frac (1889918585167) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1889918584325 : Int) * 1099511627776 = (1889918584325 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082E0LogPositive.lo = q11EdgeS003G028082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1889918585167 : Int) * 1099511627776 = (1889918585167 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G028082E0LogPositive.hi = q11EdgeS003G028082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082E0AtanMagnitude : Rat := ((480342292776660667441 : Rat) / 80918746130000000000)
def q11EdgeS003G028082E0AtanReduced : Rat := ((80918746130000000000 : Rat) / 480342292776660667441)
def q11EdgeS003G028082E0AtanRatio : Rat := ((-156667308256660667441 : Rat) / 2002287917236642669764)
def q11EdgeS003G028082E0AtanDown : Rat := ((-43015174201 : Rat) / 549755813888)
def q11EdgeS003G028082E0AtanUp : Rat := ((-86030348401 : Rat) / 1099511627776)
def q11EdgeS003G028082E0AtanIndex : Nat := 1
theorem q11EdgeS003G028082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082E0AtanArgument = q11EdgeS003G028082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082E0AtanArgument = N3.frac (480342292776660667441) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (480342292776660667441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480342292776660667441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082E0AtanMagnitude = N3.frac (480342292776660667441) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (480342292776660667441 : Int) * 80918746130000000000 = (480342292776660667441 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082E0AtanArgument = q11EdgeS003G028082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082E0AtanMagnitude = q11EdgeS003G028082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G028082E0AtanMagnitude = N3.frac (480342292776660667441) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (480342292776660667441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399423546646660667440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (480342292776660667441 : Int) = (80918746130000000000 : Int) * 1 * (480342292776660667441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082E0AtanMagnitude) = N3.frac (80918746130000000000) (480342292776660667441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082E0AtanReduced = N3.frac (80918746130000000000) (480342292776660667441) := rfl
  have hInt14 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 480342292776660667441 = (80918746130000000000 : Int) * 480342292776660667441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082E0AtanMagnitude) = q11EdgeS003G028082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082E0AtanIndex_exact : atIdx q11EdgeS003G028082E0AtanReduced = q11EdgeS003G028082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G028082E0AtanReduced = N3.frac (80918746130000000000) (480342292776660667441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (480342292776660667441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480342292776660667440 rfl
  have hInt12 : (1 : Int) * 480342292776660667441 ≤ (80918746130000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167007676263339332559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (480342292776660667441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480342292776660667440 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (80918746130000000000 : Int) * 8 < (3 : Int) * 480342292776660667441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793676909289982002322 rfl
  have hBridge25 : q11EdgeS003G028082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082E0AtanIndex]
theorem q11EdgeS003G028082E0AtanRatio_exact : (q11EdgeS003G028082E0AtanReduced - (q11EdgeS003G028082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082E0AtanReduced * ((q11EdgeS003G028082E0AtanIndex : Rat) / 4)) = q11EdgeS003G028082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G028082E0AtanReduced = N3.frac (80918746130000000000) (480342292776660667441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1921369171106642669764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 4 - (1 : Int) * 480342292776660667441) * (1921369171106642669764 : Int) = (-156667308256660667441 : Int) * 480342292776660667441 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082E0AtanReduced - ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-156667308256660667441) (1921369171106642669764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (1 : Int) * (480342292776660667441 : Int) = (20229686532500000000 : Int) * 480342292776660667441 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082E0AtanReduced * ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (20229686532500000000) (480342292776660667441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 480342292776660667441 + (20229686532500000000 : Int) * 1) * (480342292776660667441 : Int) = (500571979309160667441 : Int) * 1 * 480342292776660667441 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082E0AtanReduced * ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (500571979309160667441) (480342292776660667441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921369171106642669764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (480342292776660667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2002287917236642669764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (500571979309160667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-156667308256660667441 : Int) * 480342292776660667441 * (2002287917236642669764 : Int) = (-156667308256660667441 : Int) * 1921369171106642669764 * (500571979309160667441 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082E0AtanReduced - ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082E0AtanReduced * ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-156667308256660667441) (2002287917236642669764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082E0AtanRatio = N3.frac (-156667308256660667441) (2002287917236642669764) := rfl
  have hInt35 : (2002287917236642669764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2002287917236642669764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-156667308256660667441 : Int) * 2002287917236642669764 = (-156667308256660667441 : Int) * 2002287917236642669764 := rfl
  have hBridge38 : ((q11EdgeS003G028082E0AtanReduced - ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082E0AtanReduced * ((q11EdgeS003G028082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082E0AtanDown_exact : rdn q11EdgeS003G028082E0AtanRatio = q11EdgeS003G028082E0AtanDown := by
  have hBridge1 : q11EdgeS003G028082E0AtanRatio = N3.frac (-156667308256660667441) (2002287917236642669764) := rfl
  have hInt2 : 0 < (2002287917236642669764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86030348402 : Int) * 2002287917236642669764 ≤ (-156667308256660667441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417974708447836675912 rfl
  have hInt4 : (-156667308256660667441 : Int) * 1099511627776 < ((-86030348402 : Int)+1) * 2002287917236642669764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1584313208788805993851 rfl
  have hBridge5 : (rdn q11EdgeS003G028082E0AtanRatio) = N3.frac (-86030348402) 1099511627776 := root129_rdn_cert (-86030348402 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86030348402 : Int) * 549755813888 = (-43015174201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082E0AtanRatio) = q11EdgeS003G028082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082E0AtanUp_exact : rup q11EdgeS003G028082E0AtanRatio = q11EdgeS003G028082E0AtanUp := by
  have hBridge1 : q11EdgeS003G028082E0AtanRatio = N3.frac (-156667308256660667441) (2002287917236642669764) := rfl
  have hInt2 : 0 < (2002287917236642669764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86030348401 : Int)-1) * 2002287917236642669764 < (-156667308256660667441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417974708447836675911 rfl
  have hInt4 : (-156667308256660667441 : Int) * 1099511627776 ≤ (-86030348401 : Int) * 2002287917236642669764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584313208788805993852 rfl
  have hBridge5 : (rup q11EdgeS003G028082E0AtanRatio) = N3.frac (-86030348401) 1099511627776 := root129_rup_cert (-86030348401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082E0AtanUp = N3.frac (-86030348401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86030348401 : Int) * 1099511627776 = (-86030348401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082E0AtanRatio) = q11EdgeS003G028082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082E0AtanH0 : Rat := ((8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G028082E0AtanH1 : Rat := ((9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G028082E0AtanH2 : Rat := ((19048375315344738682040399828188252932703044304685913928938781437671735317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G028082E0AtanH3 : Rat := ((9000197096055920122451379073346971524209722435039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G028082E0AtanH4 : Rat := ((3307893257036348846546375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G028082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082E0AtanP1 : Rat := ((1850305211542375988401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G028082E0AtanP2 : Rat := ((3423629375860876756613463428015961686536801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G028082E0AtanP3 : Rat := ((6334759276544952240441911854750531640049414367709955377035645201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G028082E0AtanP4 : Rat := ((11721238103257536530134266615364605145850246447624025244874421554664755094301127313601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G028082E0AtanP5 : Rat := ((21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G028082E0AtanP6 : Rat := ((40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G028082E0AtanH6_exact : hsum (-q11EdgeS003G028082E0AtanDown ^ 2) 6 0 = q11EdgeS003G028082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge8 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (-1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082E0AtanH5_exact : hsum (-q11EdgeS003G028082E0AtanDown ^ 2) 5 1 = q11EdgeS003G028082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge8 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (-1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1850305211542375988401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH6)) = q11EdgeS003G028082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E0AtanDown ^ 2) 5 0 q11EdgeS003G028082E0AtanH6 q11EdgeS003G028082E0AtanH5 q11EdgeS003G028082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c0a7dc531d7c111 : q11EdgeS003G028082E0AtanH4 = N3.frac (3307893257036348846546375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanH4_exact : hsum (-q11EdgeS003G028082E0AtanDown ^ 2) 4 2 = q11EdgeS003G028082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge8 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (-1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E0AtanH4 = N3.frac (3307893257036348846546375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c0a7dc531d7c111
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1850305211542375988401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1850305211542375988401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH5) = N3.frac (-1850305211542375988401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1850305211542375988401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307893257036348846546375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH5)) = N3.frac (3307893257036348846546375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307893257036348846546375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307893257036348846546375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH5)) = q11EdgeS003G028082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E0AtanDown ^ 2) 4 1 q11EdgeS003G028082E0AtanH5 q11EdgeS003G028082E0AtanH4 q11EdgeS003G028082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cada5fa69db82dfd : q11EdgeS003G028082E0AtanH3 = N3.frac (9000197096055920122451379073346971524209722435039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanH3_exact : hsum (-q11EdgeS003G028082E0AtanDown ^ 2) 3 3 = q11EdgeS003G028082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge8 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (-1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E0AtanH3 = N3.frac (9000197096055920122451379073346971524209722435039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cada5fa69db82dfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E0AtanH4 = N3.frac (3307893257036348846546375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c0a7dc531d7c111
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1850305211542375988401 : Int) * (3307893257036348846546375 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6120612132720240561988689869289951415908596375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH4) = N3.frac (-6120612132720240561988689869289951415908596375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6120612132720240561988689869289951415908596375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9000197096055920122451379073346971524209722435039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH4)) = N3.frac (9000197096055920122451379073346971524209722435039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9000197096055920122451379073346971524209722435039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9000197096055920122451379073346971524209722435039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH4)) = q11EdgeS003G028082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E0AtanDown ^ 2) 3 2 q11EdgeS003G028082E0AtanH4 q11EdgeS003G028082E0AtanH3 q11EdgeS003G028082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6ca7d9323c30651 : q11EdgeS003G028082E0AtanH2 = N3.frac (19048375315344738682040399828188252932703044304685913928938781437671735317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanH2_exact : hsum (-q11EdgeS003G028082E0AtanDown ^ 2) 2 4 = q11EdgeS003G028082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge8 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (-1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E0AtanH2 = N3.frac (19048375315344738682040399828188252932703044304685913928938781437671735317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b6ca7d9323c30651
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E0AtanH3 = N3.frac (9000197096055920122451379073346971524209722435039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cada5fa69db82dfd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1850305211542375988401 : Int) * (9000197096055920122451379073346971524209722435039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16653111591740827345748684408732324298285953234079520394347142139982639 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH3) = N3.frac (-16653111591740827345748684408732324298285953234079520394347142139982639) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16653111591740827345748684408732324298285953234079520394347142139982639 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19048375315344738682040399828188252932703044304685913928938781437671735317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH3)) = N3.frac (19048375315344738682040399828188252932703044304685913928938781437671735317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19048375315344738682040399828188252932703044304685913928938781437671735317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19048375315344738682040399828188252932703044304685913928938781437671735317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH3)) = q11EdgeS003G028082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E0AtanDown ^ 2) 2 3 q11EdgeS003G028082E0AtanH3 q11EdgeS003G028082E0AtanH2 q11EdgeS003G028082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6323f271a5f34a50 : q11EdgeS003G028082E0AtanH1 = N3.frac (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanH1_exact : hsum (-q11EdgeS003G028082E0AtanDown ^ 2) 1 5 = q11EdgeS003G028082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge8 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (-1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E0AtanH1 = N3.frac (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6323f271a5f34a50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E0AtanH2 = N3.frac (19048375315344738682040399828188252932703044304685913928938781437671735317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b6ca7d9323c30651
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1850305211542375988401 : Int) * (19048375315344738682040399828188252932703044304685913928938781437671735317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-35245308117397519633905936619346949014593309457996418852388627357184268423735556105738734058117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH2) = N3.frac (-35245308117397519633905936619346949014593309457996418852388627357184268423735556105738734058117) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-35245308117397519633905936619346949014593309457996418852388627357184268423735556105738734058117 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH2)) = N3.frac (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH2)) = q11EdgeS003G028082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E0AtanDown ^ 2) 1 4 q11EdgeS003G028082E0AtanH2 q11EdgeS003G028082E0AtanH1 q11EdgeS003G028082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68982ed7651242d3 : q11EdgeS003G028082E0AtanH0 = N3.frac (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanH0_exact : hsum (-q11EdgeS003G028082E0AtanDown ^ 2) 0 6 = q11EdgeS003G028082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge8 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (-1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E0AtanH0 = N3.frac (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68982ed7651242d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E0AtanH1 = N3.frac (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6323f271a5f34a50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1850305211542375988401 : Int) * (9601727451603896016171758401762812005540577484768308070557115501684471135000638800443172244112763 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17766126343512185523545422836328346383203372614286293352218724098144536985820400473067716487809165993240542085424061963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH1) = N3.frac (-17766126343512185523545422836328346383203372614286293352218724098144536985820400473067716487809165993240542085424061963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17766126343512185523545422836328346383203372614286293352218724098144536985820400473067716487809165993240542085424061963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH1)) = N3.frac (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082E0AtanDown ^ 2)) * q11EdgeS003G028082E0AtanH1)) = q11EdgeS003G028082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E0AtanDown ^ 2) 0 5 q11EdgeS003G028082E0AtanH1 q11EdgeS003G028082E0AtanH0 q11EdgeS003G028082E0AtanH1_exact hBridge33
theorem q11EdgeS003G028082E0AtanP0_exact : (q11EdgeS003G028082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ef28cab75421e2d : q11EdgeS003G028082E0AtanP1 = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanP1_exact : (q11EdgeS003G028082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G028082E0AtanP1 = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ef28cab75421e2d
  have hBridge2 : q11EdgeS003G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge10 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1850305211542375988401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0AtanP0 * (q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1850305211542375988401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1850305211542375988401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E0AtanP0 * (q11EdgeS003G028082E0AtanDown ^ 2)) = q11EdgeS003G028082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0AtanDown ^ 2) 0 q11EdgeS003G028082E0AtanP0 q11EdgeS003G028082E0AtanP1 q11EdgeS003G028082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_571c6f688ee7c7bc : q11EdgeS003G028082E0AtanP2 = N3.frac (3423629375860876756613463428015961686536801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanP2_exact : (q11EdgeS003G028082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G028082E0AtanP2 = N3.frac (3423629375860876756613463428015961686536801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_571c6f688ee7c7bc
  have hBridge2 : q11EdgeS003G028082E0AtanP1 = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ef28cab75421e2d
  have hBridge3 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge10 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1850305211542375988401 : Int) * (1850305211542375988401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3423629375860876756613463428015961686536801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0AtanP1 * (q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (3423629375860876756613463428015961686536801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3423629375860876756613463428015961686536801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3423629375860876756613463428015961686536801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E0AtanP1 * (q11EdgeS003G028082E0AtanDown ^ 2)) = q11EdgeS003G028082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0AtanDown ^ 2) 1 q11EdgeS003G028082E0AtanP1 q11EdgeS003G028082E0AtanP2 q11EdgeS003G028082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_668f983d0af99b4a : q11EdgeS003G028082E0AtanP3 = N3.frac (6334759276544952240441911854750531640049414367709955377035645201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanP3_exact : (q11EdgeS003G028082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G028082E0AtanP3 = N3.frac (6334759276544952240441911854750531640049414367709955377035645201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_668f983d0af99b4a
  have hBridge2 : q11EdgeS003G028082E0AtanP2 = N3.frac (3423629375860876756613463428015961686536801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_571c6f688ee7c7bc
  have hBridge3 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge10 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3423629375860876756613463428015961686536801 : Int) * (1850305211542375988401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6334759276544952240441911854750531640049414367709955377035645201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0AtanP2 * (q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (6334759276544952240441911854750531640049414367709955377035645201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6334759276544952240441911854750531640049414367709955377035645201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6334759276544952240441911854750531640049414367709955377035645201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E0AtanP2 * (q11EdgeS003G028082E0AtanDown ^ 2)) = q11EdgeS003G028082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0AtanDown ^ 2) 2 q11EdgeS003G028082E0AtanP2 q11EdgeS003G028082E0AtanP3 q11EdgeS003G028082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ca018871138be6cb : q11EdgeS003G028082E0AtanP4 = N3.frac (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanP4_exact : (q11EdgeS003G028082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G028082E0AtanP4 = N3.frac (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca018871138be6cb
  have hBridge2 : q11EdgeS003G028082E0AtanP3 = N3.frac (6334759276544952240441911854750531640049414367709955377035645201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_668f983d0af99b4a
  have hBridge3 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge10 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6334759276544952240441911854750531640049414367709955377035645201 : Int) * (1850305211542375988401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0AtanP3 * (q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E0AtanP3 * (q11EdgeS003G028082E0AtanDown ^ 2)) = q11EdgeS003G028082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0AtanDown ^ 2) 3 q11EdgeS003G028082E0AtanP3 q11EdgeS003G028082E0AtanP4 q11EdgeS003G028082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_181b3892de42e49d : q11EdgeS003G028082E0AtanP5 = N3.frac (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanP5_exact : (q11EdgeS003G028082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G028082E0AtanP5 = N3.frac (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_181b3892de42e49d
  have hBridge2 : q11EdgeS003G028082E0AtanP4 = N3.frac (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca018871138be6cb
  have hBridge3 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge10 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11721238103257536530134266615364605145850246447624025244874421554664755094301127313601 : Int) * (1850305211542375988401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0AtanP4 * (q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E0AtanP4 * (q11EdgeS003G028082E0AtanDown ^ 2)) = q11EdgeS003G028082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0AtanDown ^ 2) 4 q11EdgeS003G028082E0AtanP4 q11EdgeS003G028082E0AtanP5 q11EdgeS003G028082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_efdfeba791cb2a5f : q11EdgeS003G028082E0AtanP6 = N3.frac (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanP6_exact : (q11EdgeS003G028082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G028082E0AtanP6 = N3.frac (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efdfeba791cb2a5f
  have hBridge2 : q11EdgeS003G028082E0AtanP5 = N3.frac (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_181b3892de42e49d
  have hBridge3 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43015174201 : Int) * (-43015174201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1850305211542375988401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E0AtanDown ^ 2) = (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanDown) := pow_two q11EdgeS003G028082E0AtanDown
  have hBridge10 : (q11EdgeS003G028082E0AtanDown ^ 2) = N3.frac (1850305211542375988401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21687867948186494018268060921456398343071760636644590659946213013429858158858607868000535363853880265542001 : Int) * (1850305211542375988401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E0AtanP5 * (q11EdgeS003G028082E0AtanDown ^ 2)) = N3.frac (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E0AtanP5 * (q11EdgeS003G028082E0AtanDown ^ 2)) = q11EdgeS003G028082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E0AtanDown ^ 2) 5 q11EdgeS003G028082E0AtanP5 q11EdgeS003G028082E0AtanP6 q11EdgeS003G028082E0AtanP5_exact hBridge19
def q11EdgeS003G028082E0AtanSeries : QI := ⟨((-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449 : Rat) / (45045 * 2 ^ 507)), ((-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G028082E0AtanShifted : QI := ⟨((300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G028082E0AtanPositive : QI := ⟨((2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G028082E0AtanValue : QI := ⟨((385901841135 : Rat) / 274877906944), ((771803682271 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2ce885f10ff6353e : q11EdgeS003G028082E0AtanSeries.lo = N3.frac (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ae3b8132f597600 : q11EdgeS003G028082E0AtanSeries.hi = N3.frac (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanSeries_exact : atser q11EdgeS003G028082E0AtanRatio = q11EdgeS003G028082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082E0AtanRatio q11EdgeS003G028082E0AtanDown q11EdgeS003G028082E0AtanUp q11EdgeS003G028082E0AtanH0 q11EdgeS003G028082E0AtanP6 q11EdgeS003G028082E0AtanSeries
    q11EdgeS003G028082E0AtanDown_exact q11EdgeS003G028082E0AtanUp_exact q11EdgeS003G028082E0AtanH0_exact q11EdgeS003G028082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E0AtanDown = N3.frac (-43015174201) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082E0AtanUp = N3.frac (-86030348401) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082E0AtanH0 = N3.frac (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68982ed7651242d3
  have hBridge7 : q11EdgeS003G028082E0AtanP6 = N3.frac (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efdfeba791cb2a5f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-43015174201 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43015174200 rfl
  have hBridge11 : q11EdgeS003G028082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-43015174201 : Int) * (8720022767768927524591454509771519451031279608004131159731994821227386723061401024714159968195469726512037281045015454197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-375093298392266585585245127093788965894570381438236695763523913708325892524480709097199497263308749904937111767557735085021091571597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanH0) = N3.frac (-375093298392266585585245127093788965894570381438236695763523913708325892524480709097199497263308749904937111767557735085021091571597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G028082E0AtanDown) = N3.frac (43015174201) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43015174201) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43015174201 : Int) * (40129175091772326696529739866473249255922041332677288518831801797803659698982855956363162250942281405469830667229662134354330401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1726163457115016794682309622533561296249980238800635759353887223351229401147070771475451878643509511052647880400855978783624988857725184601 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G028082E0AtanDown) * q11EdgeS003G028082E0AtanP6) = N3.frac (1726163457115016794682309622533561296249980238800635759353887223351229401147070771475451878643509511052647880400855978783624988857725184601) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1726163457115016794682309622533561296249980238800635759353887223351229401147070771475451878643509511052647880400855978783624988857725184601 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1726163457115016794682309622533561296249980238800635759353887223351229401147070771475451878643509511052647880400855978783624988857725184601 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G028082E0AtanDown) * q11EdgeS003G028082E0AtanP6) / (13 : Rat)) = N3.frac (1726163457115016794682309622533561296249980238800635759353887223351229401147070771475451878643509511052647880400855978783624988857725184601) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-375093298392266585585245127093788965894570381438236695763523913708325892524480709097199497263308749904937111767557735085021091571597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1726163457115016794682309622533561296249980238800635759353887223351229401147070771475451878643509511052647880400855978783624988857725184601 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanH0) - (((-q11EdgeS003G028082E0AtanDown) * q11EdgeS003G028082E0AtanP6) / (13 : Rat))) = N3.frac (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-375093298392266585585245127093788965894570381438236695763523913708325892524480709097199497263308749904937111767557735085021091571597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1726163457115016794682309622533561296249980238800635759353887223351229401147070771475451878643509511052647880400855978783624988857725184601 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1473744912870177055282926019983994144905878196221739068254622062893839038340446620553062717209756183544147054029074122983440745550149540273022219062997127519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanH0) + (((-q11EdgeS003G028082E0AtanDown) * q11EdgeS003G028082E0AtanP6) / (13 : Rat))) = N3.frac (-1473744912870177055282926019983994144905878196221739068254622062893839038340446620553062717209756183544147054029074122983440745550149540273022219062997127519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86030348401 : Int) * 549755813888 - (-43015174201 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G028082E0AtanUp - q11EdgeS003G028082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1473744912870177055282926019983994144905878196221739068254622062893839038340446620553062717209756183544147054029074122983440745550149540273022219062997127519 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanH0) + (((-q11EdgeS003G028082E0AtanDown) * q11EdgeS003G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G028082E0AtanUp - q11EdgeS003G028082E0AtanDown)) = N3.frac (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G028082E0AtanSeries.lo = N3.frac (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ce885f10ff6353e
  have hBridge53 : q11EdgeS003G028082E0AtanSeries.hi = N3.frac (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ae3b8132f597600
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanH0) - (((-q11EdgeS003G028082E0AtanDown) * q11EdgeS003G028082E0AtanP6) / (13 : Rat))) = q11EdgeS003G028082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G028082E0AtanDown * q11EdgeS003G028082E0AtanH0) + (((-q11EdgeS003G028082E0AtanDown) * q11EdgeS003G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G028082E0AtanUp - q11EdgeS003G028082E0AtanDown)) = q11EdgeS003G028082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a09bb9881863f420 : q11EdgeS003G028082E0AtanShifted.lo = N3.frac (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de3c8f8a1fb3392b : q11EdgeS003G028082E0AtanShifted.hi = N3.frac (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanShifted_exact : atanS q11EdgeS003G028082E0AtanReduced = q11EdgeS003G028082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082E0AtanReduced q11EdgeS003G028082E0AtanRatio q11EdgeS003G028082E0AtanIndex q11EdgeS003G028082E0AtanSeries q11EdgeS003G028082E0AtanShifted
    q11EdgeS003G028082E0AtanIndex_exact q11EdgeS003G028082E0AtanRatio_exact q11EdgeS003G028082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082E0AtanSeries.lo = N3.frac (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ce885f10ff6353e
  have hBridge9 : q11EdgeS003G028082E0AtanSeries.hi = N3.frac (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ae3b8132f597600
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1473744912870189017595683827050381293311562353801522080617676951299651360778904444572812666410202508425666053549985717833251923482082510794195003098526412449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082E0AtanSeries.lo) = N3.frac (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1473744912853011630057219981157995115704702271387456157691103553922836752543776104198675956667969173239887410982089942793943216091125436993667538788140945759 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082E0AtanSeries.hi) = N3.frac (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082E0AtanShifted.lo = N3.frac (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a09bb9881863f420
  have hBridge21 : q11EdgeS003G028082E0AtanShifted.hi = N3.frac (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de3c8f8a1fb3392b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082E0AtanSeries.lo) = q11EdgeS003G028082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082E0AtanSeries.hi) = q11EdgeS003G028082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_faf797465e34bce6 : q11EdgeS003G028082E0AtanPositive.lo = N3.frac (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68b3c990d4568b08 : q11EdgeS003G028082E0AtanPositive.hi = N3.frac (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E0AtanPositive_exact : atanP q11EdgeS003G028082E0AtanMagnitude = q11EdgeS003G028082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082E0AtanMagnitude q11EdgeS003G028082E0AtanReduced q11EdgeS003G028082E0AtanShifted q11EdgeS003G028082E0AtanPositive
    q11EdgeS003G028082E0AtanReduced_exact q11EdgeS003G028082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E0AtanMagnitude = N3.frac (480342292776660667441) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (480342292776660667441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399423546646660667440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082E0AtanShifted.lo = N3.frac (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a09bb9881863f420
  have hBridge24 : q11EdgeS003G028082E0AtanShifted.hi = N3.frac (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de3c8f8a1fb3392b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (300396024566172441311646998928042573787231494981493679441158622061108041822437558665891421667207596443645087969682566192935138428707882153548870413709601806738520260068049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082E0AtanShifted.hi) = N3.frac (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (300396024564534277976208173782783413220543474307090744498689726200092614164704527922181415092753311021424269516565788263097215359067940431578152669970523760158938142752047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082E0AtanShifted.lo) = N3.frac (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082E0AtanPositive.lo = N3.frac (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faf797465e34bce6
  have hBridge46 : q11EdgeS003G028082E0AtanPositive.hi = N3.frac (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68b3c990d4568b08
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082E0AtanShifted.hi) = q11EdgeS003G028082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082E0AtanShifted.lo) = q11EdgeS003G028082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082E0AtanValue_exact : atanI q11EdgeS003G028082E0AtanArgument = q11EdgeS003G028082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082E0AtanArgument q11EdgeS003G028082E0AtanMagnitude q11EdgeS003G028082E0AtanPositive q11EdgeS003G028082E0AtanValue
    q11EdgeS003G028082E0AtanMagnitude_exact q11EdgeS003G028082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E0AtanArgument = N3.frac (480342292776660667441) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (480342292776660667441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480342292776660667441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082E0AtanPositive.lo = N3.frac (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faf797465e34bce6
  have hBridge10 : q11EdgeS003G028082E0AtanPositive.hi = N3.frac (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68b3c990d4568b08
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1543607364540 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1459038893544005735528794581619825998811567512119125932823348795980817619395381730283717266678181240820367147836779295072553141862155747070967164450550951962030907857043456 rfl
  have hInt13 : (2526920012843556187835443898028182823787162159062930949207252306487795419381749654787307546557876308767130891766383485370813545099091445899076101751648667742026728730672431 : Int) * 1099511627776 < ((1543607364540 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 340886398602987801272281222745398657091736210586072473454420487172140716286363451902768345001754705943081224801476849930012670163105575317792400066825048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G028082E0AtanPositive.lo) = N3.frac (1543607364540) 1099511627776 := root129_rdn_cert (1543607364540 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1543607364542 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1460293246803510280679324128872608643608459524020586945978647586348230319380487116351842098254707200793372671177403459316998426795723832090118894606594342237953751030693887 rfl
  have hInt17 : (2526920012845194351179882349634176952037855558759160007429237720962336839070871531946782344810739320100284138277899943034468710031922668346059648555514052400550108670575313 : Int) * 1099511627776 ≤ (1543607364542 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 339632045343483256121751675492616012294844198684611460299121696804728016301258065834643513425228745970075701460852685685567385229537490298640669910781657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G028082E0AtanPositive.hi) = N3.frac (1543607364542) 1099511627776 := root129_rup_cert (1543607364542 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082E0AtanValue.lo = N3.frac (385901841135) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G028082E0AtanValue.hi = N3.frac (771803682271) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1543607364540 : Int) * 274877906944 = (385901841135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082E0AtanPositive.lo) = q11EdgeS003G028082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1543607364542 : Int) * 549755813888 = (771803682271 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082E0AtanPositive.hi) = q11EdgeS003G028082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082E0 : EV := ⟨⟨((122837466261 : Rat) / 549755813888), ((959667709 : Rat) / 4294967296)⟩, ⟨((1889918584325 : Rat) / 2199023255552), ((1889918585167 : Rat) / 2199023255552)⟩, ⟨((385901841135 : Rat) / 274877906944), ((771803682271 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G028082E0AtU_exact : edge q11EdgeS003G028082E0U q11EdgeS003G028082Y = q11EdgeS003G028082E0 := by
  refine q11Edge082_exact q11EdgeS003G028082E0U q11EdgeS003G028082Y q11EdgeS003G028082E0LogArgument q11EdgeS003G028082E0AtanArgument q11EdgeS003G028082E0LogValue q11EdgeS003G028082E0AtanValue q11EdgeS003G028082E0
    q11EdgeS003G028082E0LogArgument_exact q11EdgeS003G028082E0AtanArgument_exact q11EdgeS003G028082E0LogValue_exact q11EdgeS003G028082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E0U = N3.frac (480342292776660667441) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (480342292776660667441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480342292776660667441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082E0LogValue.lo = N3.frac (1889918584325) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082E0LogValue.hi = N3.frac (1889918585167) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1889918584325 : Int) * (2199023255552 : Int) = (1889918584325 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.lo) = N3.frac (1889918584325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1889918585167 : Int) * (2199023255552 : Int) = (1889918585167 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.hi) = N3.frac (1889918585167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082E0AtanValue.lo = N3.frac (385901841135) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G028082E0AtanValue.hi = N3.frac (771803682271) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1889918584325 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-309104671227 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.lo) - (1 : Rat)) = N3.frac (-309104671227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (480342292776660667441 : Int) * (-309104671227 : Int) * (453533279545967812521324707840000 : Int) = (-148476046485153072548292688420107 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.lo) - (1 : Rat))) = N3.frac (-148476046485153072548292688420107) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (385901841135 : Int) * (88580718661321838383071232 : Int) = (48791707990472900089921875 : Int) * 41248611482475809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.lo) = N3.frac (48791707990472900089921875) (88580718661321838383071232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-148476046485153072548292688420107 : Int) * 88580718661321838383071232 + (48791707990472900089921875 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (101337498426068175912107311579893 : Int) * 453533279545967812521324707840000 * 88580718661321838383071232 := rfl
  have hBridge57 : ((q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.lo)) = N3.frac (101337498426068175912107311579893) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1889918585167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-309104670385 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.hi) - (1 : Rat)) = N3.frac (-309104670385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (480342292776660667441 : Int) * (-309104670385 : Int) * (90706655909193562504264941568000 : Int) = (-29695209216140972406068881286957 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.hi) - (1 : Rat))) = N3.frac (-29695209216140972406068881286957) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (771803682271 : Int) * (177161437322643676766142464 : Int) = (97583415981072235720671875 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.hi) = N3.frac (97583415981072235720671875) (177161437322643676766142464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29695209216140972406068881286957 : Int) * 177161437322643676766142464 + (97583415981072235720671875 : Int) * 90706655909193562504264941568000) * (90706655909193562504264941568000 : Int) = (20267499766168012282915118713043 : Int) * 90706655909193562504264941568000 * 177161437322643676766142464 := rfl
  have hBridge77 : ((q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.hi)) = N3.frac (20267499766168012282915118713043) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (245674932522 : Int) * 453533279545967812521324707840000 ≤ (101337498426068175912107311579893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257052950311829376956002329427968 rfl
  have hInt80 : (101337498426068175912107311579893 : Int) * 1099511627776 < ((245674932522 : Int)+1) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196480329234138435565322378412031 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.lo))) = N3.frac (245674932522) 1099511627776 := root129_rdn_cert (245674932522 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90706655909193562504264941568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((245674933504 : Int)-1) * 90706655909193562504264941568000 < (20267499766168012282915118713043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78460084499400337005606619578367 rfl
  have hInt84 : (20267499766168012282915118713043 : Int) * 1099511627776 ≤ (245674933504 : Int) * 90706655909193562504264941568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12246571409793225498658321989632 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.hi))) = N3.frac (245674933504) 1099511627776 := root129_rup_cert (245674933504 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082E0.g.lo = N3.frac (122837466261) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (245674932522 : Int) * 549755813888 = (122837466261 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.lo))) = q11EdgeS003G028082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082E0.g.hi = N3.frac (959667709) (4294967296) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (245674933504 : Int) * 4294967296 = (959667709 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E0AtanValue.hi))) = q11EdgeS003G028082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082E0.l.lo = N3.frac (1889918584325) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1889918584325 : Int) * 2199023255552 = (1889918584325 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.lo) = q11EdgeS003G028082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082E0.l.hi = N3.frac (1889918585167) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1889918585167 : Int) * 2199023255552 = (1889918585167 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E0LogValue.hi) = q11EdgeS003G028082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082E0.a.lo = N3.frac (385901841135) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (385901841135 : Int) * 274877906944 = (385901841135 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G028082E0AtanValue.lo = q11EdgeS003G028082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082E0.a.hi = N3.frac (771803682271) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (771803682271 : Int) * 549755813888 = (771803682271 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G028082E0AtanValue.hi = q11EdgeS003G028082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082E0_exact : edge (q11EdgeS003G028082X) q11EdgeS003G028082Y = q11EdgeS003G028082E0 := by
  rw [q11EdgeS003G028082E0U_exact]
  exact q11EdgeS003G028082E0AtU_exact

end Li2Lean.P0.Q11Data
end
