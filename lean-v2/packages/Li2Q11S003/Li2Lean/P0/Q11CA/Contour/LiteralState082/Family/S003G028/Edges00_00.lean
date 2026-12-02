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
def q11EdgeS003G028082P00U : Rat := ((428781528423565906191 : Rat) / 206243057412379045000)
def q11EdgeS003G028082P00LogArgument : Rat := ((190401442592500647086871356583403012128481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082P00AtanArgument : Rat := ((428781528423565906191 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082P00U_exact : q11EdgeS003G028082X - pinnedEdge 0 = q11EdgeS003G028082P00U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (8 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (428781528423565906191 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 0) = N3.frac (428781528423565906191) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P00U = N3.frac (428781528423565906191) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428781528423565906191 : Int) * 206243057412379045000 = (428781528423565906191 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 0) = q11EdgeS003G028082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P00LogArgument_exact : q11EdgeS003G028082P00U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P00LogArgument := by
  have hBridge1 : q11EdgeS003G028082P00U = N3.frac (428781528423565906191) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428781528423565906191 : Int) * (428781528423565906191 : Int) * (42536198730805878937137606755112025000000 : Int) = (183853599117249257109971356583403012128481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082P00U * q11EdgeS003G028082P00U) = N3.frac (183853599117249257109971356583403012128481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00U ^ 2) = (q11EdgeS003G028082P00U * q11EdgeS003G028082P00U) := pow_two q11EdgeS003G028082P00U
  have hBridge8 : (q11EdgeS003G028082P00U ^ 2) = N3.frac (183853599117249257109971356583403012128481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((183853599117249257109971356583403012128481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (190401442592500647086871356583403012128481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P00U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (190401442592500647086871356583403012128481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P00LogArgument = N3.frac (190401442592500647086871356583403012128481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190401442592500647086871356583403012128481 : Int) * 42536198730805878937137606755112025000000 = (190401442592500647086871356583403012128481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082P00U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P00AtanArgument_exact : q11EdgeS003G028082P00U / q11EdgeS003G028082Y = q11EdgeS003G028082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P00U = N3.frac (428781528423565906191) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (428781528423565906191 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (428781528423565906191 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P00U / q11EdgeS003G028082Y) = N3.frac (428781528423565906191) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P00AtanArgument = N3.frac (428781528423565906191) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (428781528423565906191 : Int) * 80918746130000000000 = (428781528423565906191 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P00U / q11EdgeS003G028082Y) = q11EdgeS003G028082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P00LogK : Int := 2
def q11EdgeS003G028082P00LogDown : Rat := ((153801795825 : Rat) / 137438953472)
def q11EdgeS003G028082P00LogUp : Rat := ((1230414366601 : Rat) / 1099511627776)
def q11EdgeS003G028082P00LogY : Rat := ((16362842353 : Rat) / 291240749297)
theorem q11EdgeS003G028082P00LogK_exact : logRed q11EdgeS003G028082P00LogArgument = q11EdgeS003G028082P00LogK := by
  have hBridge1 : q11EdgeS003G028082P00LogArgument = N3.frac (190401442592500647086871356583403012128481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2232927176082907608740225591469881149921 : Int) * 190401442592500647086871356583403012128481 + (-9995076387074456745854805230460707253843 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P00LogArgument.num = (190401442592500647086871356583403012128481 : Int) ∧ q11EdgeS003G028082P00LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (2232927176082907608740225591469881149921) (-9995076387074456745854805230460707253843) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 190401442592500647086871356583403012128481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (190401442592500647086871356583403012128481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 190401442592500647086871356583403012128481 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (190401442592500647086871356583403012128481 : Int) * 1 * (340289589846447031497100854040896200000000 : Int) = (190401442592500647086871356583403012128481 : Int) * 42536198730805878937137606755112025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P00LogArgument / pow2z (3 : Int)) = N3.frac (190401442592500647086871356583403012128481) (340289589846447031497100854040896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (190401442592500647086871356583403012128481 : Int) * 3 ≤ (4 : Int) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789954031608286184727789346413375763614557 rfl
  have hBridge42 : (q11EdgeS003G028082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (340289589846447031497100854040896200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340289589846447031497100854040896199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (190401442592500647086871356583403012128481 : Int) * 3 < (2 : Int) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109374851915392121733587638331583363614556 rfl
  have hBridge46 : (q11EdgeS003G028082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 190401442592500647086871356583403012128481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G028082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS003G028082P00LogDown_exact : rdn (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK) = q11EdgeS003G028082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogArgument = N3.frac (190401442592500647086871356583403012128481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (170144794923223515748550427020448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190401442592500647086871356583403012128481 : Int) * 1 * (170144794923223515748550427020448100000000 : Int) = (190401442592500647086871356583403012128481 : Int) * 42536198730805878937137606755112025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK) = N3.frac (190401442592500647086871356583403012128481) (170144794923223515748550427020448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (170144794923223515748550427020448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1230414366600 : Int) * 170144794923223515748550427020448100000000 ≤ (190401442592500647086871356583403012128481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34046168841439225602605561134154760288256 rfl
  have hInt18 : (190401442592500647086871356583403012128481 : Int) * 1099511627776 < ((1230414366600 : Int)+1) * 170144794923223515748550427020448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136098626081784290145944865886293339711743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK)) = N3.frac (1230414366600) 1099511627776 := root129_rdn_cert (1230414366600 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P00LogDown = N3.frac (153801795825) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1230414366600 : Int) * 137438953472 = (153801795825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK)) = q11EdgeS003G028082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P00LogUp_exact : rup (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK) = q11EdgeS003G028082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogArgument = N3.frac (190401442592500647086871356583403012128481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (170144794923223515748550427020448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190401442592500647086871356583403012128481 : Int) * 1 * (170144794923223515748550427020448100000000 : Int) = (190401442592500647086871356583403012128481 : Int) * 42536198730805878937137606755112025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK) = N3.frac (190401442592500647086871356583403012128481) (170144794923223515748550427020448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (170144794923223515748550427020448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1230414366601 : Int)-1) * 170144794923223515748550427020448100000000 < (190401442592500647086871356583403012128481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34046168841439225602605561134154760288255 rfl
  have hInt18 : (190401442592500647086871356583403012128481 : Int) * 1099511627776 ≤ (1230414366601 : Int) * 170144794923223515748550427020448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136098626081784290145944865886293339711744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK)) = N3.frac (1230414366601) 1099511627776 := root129_rup_cert (1230414366601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P00LogUp = N3.frac (1230414366601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1230414366601 : Int) * 1099511627776 = (1230414366601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P00LogArgument / pow2z q11EdgeS003G028082P00LogK)) = q11EdgeS003G028082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P00LogY_exact : logCoordinate q11EdgeS003G028082P00LogDown = q11EdgeS003G028082P00LogY := by
  have hBridge1 : q11EdgeS003G028082P00LogDown = N3.frac (153801795825) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((153801795825 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (16362842353 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P00LogDown - (1 : Rat)) = N3.frac (16362842353) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((153801795825 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (291240749297 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P00LogDown + (1 : Rat)) = N3.frac (291240749297) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16362842353 : Int) * 137438953472 * (291240749297 : Int) = (16362842353 : Int) * 137438953472 * (291240749297 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P00LogDown - (1 : Rat)) / (q11EdgeS003G028082P00LogDown + (1 : Rat))) = N3.frac (16362842353) (291240749297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P00LogDown = ((q11EdgeS003G028082P00LogDown - (1 : Rat)) / (q11EdgeS003G028082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P00LogDown = N3.frac (16362842353) (291240749297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt23 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16362842353 : Int) * 291240749297 = (16362842353 : Int) * 291240749297 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P00LogDown = q11EdgeS003G028082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P00LogH0 : Rat := ((1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572 : Rat) / 1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435)
def q11EdgeS003G028082P00LogH1 : Rat := ((5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593 : Rat) / 16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715)
def q11EdgeS003G028082P00LogH2 : Rat := ((38533094365558432974251666825753207619086751375957990652833726869644832 : Rat) / 192230985369809241881545761490628594712662973413995263751107646654468635)
def q11EdgeS003G028082P00LogH3 : Rat := ((64911066370092505694375068477337188109679653869 : Rat) / 453261788746405938849353067121816383676116747903)
def q11EdgeS003G028082P00LogH4 : Rat := ((85040236186425476465980 : Rat) / 763390566459702053947881)
def q11EdgeS003G028082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P00LogP1 : Rat := ((267742609869130576609 : Rat) / 84821174051078005994209)
def q11EdgeS003G028082P00LogP2 : Rat := ((71686105139533458041324024958692817938881 : Rat) / 7194631567403268870624651859076450534541535681)
def q11EdgeS003G028082P00LogP3 : Rat := ((19193424881411582993552237045525189866671397742655702450234529 : Rat) / 610257096412092831369986544414693951468771344171413535717802052871329)
def q11EdgeS003G028082P00LogP4 : Rat := ((5138897670076245267796482697392880222662121029349664114355817121880431317051532161 : Rat) / 51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761)
def q11EdgeS003G028082P00LogP5 : Rat := ((1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049 : Rat) / 4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049)
def q11EdgeS003G028082P00LogP6 : Rat := ((368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841 : Rat) / 372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241)
theorem q11EdgeS003G028082P00LogH6_exact : hsum (q11EdgeS003G028082P00LogY ^ 2) 6 0 = q11EdgeS003G028082P00LogH6 := by
  have hBridge1 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt2 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge6 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge8 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P00LogH5_exact : hsum (q11EdgeS003G028082P00LogY ^ 2) 5 1 = q11EdgeS003G028082P00LogH5 := by
  have hBridge1 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt2 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge6 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge8 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267742609869130576609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 84821174051078005994209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH6)) = q11EdgeS003G028082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 5 0 q11EdgeS003G028082P00LogH6 q11EdgeS003G028082P00LogH5 q11EdgeS003G028082P00LogH6_exact hBridge32
theorem q11EdgeS003G028082P00LogH4_exact : hsum (q11EdgeS003G028082P00LogY ^ 2) 4 2 = q11EdgeS003G028082P00LogH4 := by
  have hBridge1 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt2 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge6 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge8 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogH4 = N3.frac (85040236186425476465980) (763390566459702053947881) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267742609869130576609 : Int) * (1 : Int) * (84821174051078005994209 : Int) = (24340237260830052419 : Int) * 84821174051078005994209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH5) = N3.frac (24340237260830052419) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (763390566459702053947881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84821174051078005994209 + (24340237260830052419 : Int) * 9) * (763390566459702053947881 : Int) = (85040236186425476465980 : Int) * 9 * 84821174051078005994209 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH5)) = N3.frac (85040236186425476465980) (763390566459702053947881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (763390566459702053947881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (763390566459702053947881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85040236186425476465980 : Int) * 763390566459702053947881 = (85040236186425476465980 : Int) * 763390566459702053947881 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH5)) = q11EdgeS003G028082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 4 1 q11EdgeS003G028082P00LogH5 q11EdgeS003G028082P00LogH4 q11EdgeS003G028082P00LogH5_exact hBridge32
theorem q11EdgeS003G028082P00LogH3_exact : hsum (q11EdgeS003G028082P00LogY ^ 2) 3 3 = q11EdgeS003G028082P00LogH3 := by
  have hBridge1 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt2 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge6 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge8 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogH3 = N3.frac (64911066370092505694375068477337188109679653869) (453261788746405938849353067121816383676116747903) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P00LogH4 = N3.frac (85040236186425476465980) (763390566459702053947881) := rfl
  have hInt19 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (763390566459702053947881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64751684106629419835621866731688054810873821129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267742609869130576609 : Int) * (85040236186425476465980 : Int) * (64751684106629419835621866731688054810873821129 : Int) = (22768894780440836964743106521304756972261820 : Int) * 84821174051078005994209 * 763390566459702053947881 := rfl
  have hBridge23 : ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH4) = N3.frac (22768894780440836964743106521304756972261820) (64751684106629419835621866731688054810873821129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64751684106629419835621866731688054810873821129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453261788746405938849353067121816383676116747903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64751684106629419835621866731688054810873821129 + (22768894780440836964743106521304756972261820 : Int) * 7) * (453261788746405938849353067121816383676116747903 : Int) = (64911066370092505694375068477337188109679653869 : Int) * 7 * 64751684106629419835621866731688054810873821129 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH4)) = N3.frac (64911066370092505694375068477337188109679653869) (453261788746405938849353067121816383676116747903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453261788746405938849353067121816383676116747903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453261788746405938849353067121816383676116747903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64911066370092505694375068477337188109679653869 : Int) * 453261788746405938849353067121816383676116747903 = (64911066370092505694375068477337188109679653869 : Int) * 453261788746405938849353067121816383676116747903 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH4)) = q11EdgeS003G028082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 3 2 q11EdgeS003G028082P00LogH4 q11EdgeS003G028082P00LogH3 q11EdgeS003G028082P00LogH4_exact hBridge32
theorem q11EdgeS003G028082P00LogH2_exact : hsum (q11EdgeS003G028082P00LogY ^ 2) 2 4 = q11EdgeS003G028082P00LogH2 := by
  have hBridge1 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt2 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge6 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge8 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogH2 = N3.frac (38533094365558432974251666825753207619086751375957990652833726869644832) (192230985369809241881545761490628594712662973413995263751107646654468635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P00LogH3 = N3.frac (64911066370092505694375068477337188109679653869) (453261788746405938849353067121816383676116747903) := rfl
  have hInt19 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453261788746405938849353067121816383676116747903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38446197073961848376309152298125718942532594682799052750221529330893727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267742609869130576609 : Int) * (64911066370092505694375068477337188109679653869 : Int) * (38446197073961848376309152298125718942532594682799052750221529330893727 : Int) = (17379458319316919588502905525497735310831338631787580522439507750221 : Int) * 84821174051078005994209 * 453261788746405938849353067121816383676116747903 := rfl
  have hBridge23 : ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH3) = N3.frac (17379458319316919588502905525497735310831338631787580522439507750221) (38446197073961848376309152298125718942532594682799052750221529330893727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38446197073961848376309152298125718942532594682799052750221529330893727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192230985369809241881545761490628594712662973413995263751107646654468635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38446197073961848376309152298125718942532594682799052750221529330893727 + (17379458319316919588502905525497735310831338631787580522439507750221 : Int) * 5) * (192230985369809241881545761490628594712662973413995263751107646654468635 : Int) = (38533094365558432974251666825753207619086751375957990652833726869644832 : Int) * 5 * 38446197073961848376309152298125718942532594682799052750221529330893727 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH3)) = N3.frac (38533094365558432974251666825753207619086751375957990652833726869644832) (192230985369809241881545761490628594712662973413995263751107646654468635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192230985369809241881545761490628594712662973413995263751107646654468635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192230985369809241881545761490628594712662973413995263751107646654468635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38533094365558432974251666825753207619086751375957990652833726869644832 : Int) * 192230985369809241881545761490628594712662973413995263751107646654468635 = (38533094365558432974251666825753207619086751375957990652833726869644832 : Int) * 192230985369809241881545761490628594712662973413995263751107646654468635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH3)) = q11EdgeS003G028082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 2 3 q11EdgeS003G028082P00LogH3 q11EdgeS003G028082P00LogH2 q11EdgeS003G028082P00LogH3_exact hBridge32
theorem q11EdgeS003G028082P00LogH1_exact : hsum (q11EdgeS003G028082P00LogY ^ 2) 1 5 = q11EdgeS003G028082P00LogH1 := by
  have hBridge1 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt2 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge6 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge8 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogH1 = N3.frac (5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593) (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P00LogH2 = N3.frac (38533094365558432974251666825753207619086751375957990652833726869644832) (192230985369809241881545761490628594712662973413995263751107646654468635) := rfl
  have hInt19 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192230985369809241881545761490628594712662973413995263751107646654468635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267742609869130576609 : Int) * (38533094365558432974251666825753207619086751375957990652833726869644832 : Int) * (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) = (10316951251768105110944580979719742236599207079441492549166307831130519597063517415196934688 : Int) * 84821174051078005994209 * 192230985369809241881545761490628594712662973413995263751107646654468635 := rfl
  have hBridge23 : ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH2) = N3.frac (10316951251768105110944580979719742236599207079441492549166307831130519597063517415196934688) (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 + (10316951251768105110944580979719742236599207079441492549166307831130519597063517415196934688 : Int) * 3) * (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) = (5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593 : Int) * 3 * 16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH2)) = N3.frac (5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593) (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593 : Int) * 16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 = (5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593 : Int) * 16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH2)) = q11EdgeS003G028082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 1 4 q11EdgeS003G028082P00LogH2 q11EdgeS003G028082P00LogH1 q11EdgeS003G028082P00LogH2_exact hBridge32
theorem q11EdgeS003G028082P00LogH0_exact : hsum (q11EdgeS003G028082P00LogY ^ 2) 0 6 = q11EdgeS003G028082P00LogH0 := by
  have hBridge1 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt2 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge6 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge8 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P00LogH0 = N3.frac (1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572) (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P00LogH1 = N3.frac (5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593) (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715) := rfl
  have hInt19 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267742609869130576609 : Int) * (5445402907272707930255777735567582334388309497418976073164317533304268611916281678603790979593 : Int) * (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) = (1457966386182146064407925571277027650199033566113429102738094933799007137915981285924096417927070850283977042140137 : Int) * 84821174051078005994209 * 16305257868062819475434499463763587776455130871018603741845453676419414276957654483565782134715 := rfl
  have hBridge23 : ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH1) = N3.frac (1457966386182146064407925571277027650199033566113429102738094933799007137915981285924096417927070850283977042140137) (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 + (1457966386182146064407925571277027650199033566113429102738094933799007137915981285924096417927070850283977042140137 : Int) * 1) * (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) = (1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572 : Int) * 1 * 1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH1)) = N3.frac (1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572) (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572 : Int) * 1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 = (1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572 : Int) * 1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P00LogY ^ 2) * q11EdgeS003G028082P00LogH1)) = q11EdgeS003G028082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 0 5 q11EdgeS003G028082P00LogH1 q11EdgeS003G028082P00LogH0 q11EdgeS003G028082P00LogH1_exact hBridge32
theorem q11EdgeS003G028082P00LogP0_exact : (q11EdgeS003G028082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P00LogP0 := by
  have hBridge1 : q11EdgeS003G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P00LogP1_exact : (q11EdgeS003G028082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P00LogP1 := by
  have hBridge1 : q11EdgeS003G028082P00LogP1 = N3.frac (267742609869130576609) (84821174051078005994209) := rfl
  have hBridge2 : q11EdgeS003G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt4 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge8 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge10 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (267742609869130576609 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 1 * 84821174051078005994209 := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogP0 * (q11EdgeS003G028082P00LogY ^ 2)) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267742609869130576609 : Int) * 84821174051078005994209 = (267742609869130576609 : Int) * 84821174051078005994209 := rfl
  have hBridge19 : (q11EdgeS003G028082P00LogP0 * (q11EdgeS003G028082P00LogY ^ 2)) = q11EdgeS003G028082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 0 q11EdgeS003G028082P00LogP0 q11EdgeS003G028082P00LogP1 q11EdgeS003G028082P00LogP0_exact hBridge19
theorem q11EdgeS003G028082P00LogP2_exact : (q11EdgeS003G028082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P00LogP2 := by
  have hBridge1 : q11EdgeS003G028082P00LogP2 = N3.frac (71686105139533458041324024958692817938881) (7194631567403268870624651859076450534541535681) := rfl
  have hBridge2 : q11EdgeS003G028082P00LogP1 = N3.frac (267742609869130576609) (84821174051078005994209) := rfl
  have hBridge3 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt4 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge8 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge10 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge9.trans hBridge8
  have hInt11 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7194631567403268870624651859076450534541535681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267742609869130576609 : Int) * (267742609869130576609 : Int) * (7194631567403268870624651859076450534541535681 : Int) = (71686105139533458041324024958692817938881 : Int) * 84821174051078005994209 * 84821174051078005994209 := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogP1 * (q11EdgeS003G028082P00LogY ^ 2)) = N3.frac (71686105139533458041324024958692817938881) (7194631567403268870624651859076450534541535681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7194631567403268870624651859076450534541535681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7194631567403268870624651859076450534541535681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71686105139533458041324024958692817938881 : Int) * 7194631567403268870624651859076450534541535681 = (71686105139533458041324024958692817938881 : Int) * 7194631567403268870624651859076450534541535681 := rfl
  have hBridge19 : (q11EdgeS003G028082P00LogP1 * (q11EdgeS003G028082P00LogY ^ 2)) = q11EdgeS003G028082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 1 q11EdgeS003G028082P00LogP1 q11EdgeS003G028082P00LogP2 q11EdgeS003G028082P00LogP1_exact hBridge19
theorem q11EdgeS003G028082P00LogP3_exact : (q11EdgeS003G028082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P00LogP3 := by
  have hBridge1 : q11EdgeS003G028082P00LogP3 = N3.frac (19193424881411582993552237045525189866671397742655702450234529) (610257096412092831369986544414693951468771344171413535717802052871329) := rfl
  have hBridge2 : q11EdgeS003G028082P00LogP2 = N3.frac (71686105139533458041324024958692817938881) (7194631567403268870624651859076450534541535681) := rfl
  have hBridge3 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt4 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge8 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge10 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge9.trans hBridge8
  have hInt11 : (7194631567403268870624651859076450534541535681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (610257096412092831369986544414693951468771344171413535717802052871329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71686105139533458041324024958692817938881 : Int) * (267742609869130576609 : Int) * (610257096412092831369986544414693951468771344171413535717802052871329 : Int) = (19193424881411582993552237045525189866671397742655702450234529 : Int) * 7194631567403268870624651859076450534541535681 * 84821174051078005994209 := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogP2 * (q11EdgeS003G028082P00LogY ^ 2)) = N3.frac (19193424881411582993552237045525189866671397742655702450234529) (610257096412092831369986544414693951468771344171413535717802052871329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610257096412092831369986544414693951468771344171413535717802052871329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610257096412092831369986544414693951468771344171413535717802052871329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19193424881411582993552237045525189866671397742655702450234529 : Int) * 610257096412092831369986544414693951468771344171413535717802052871329 = (19193424881411582993552237045525189866671397742655702450234529 : Int) * 610257096412092831369986544414693951468771344171413535717802052871329 := rfl
  have hBridge19 : (q11EdgeS003G028082P00LogP2 * (q11EdgeS003G028082P00LogY ^ 2)) = q11EdgeS003G028082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 2 q11EdgeS003G028082P00LogP2 q11EdgeS003G028082P00LogP3 q11EdgeS003G028082P00LogP2_exact hBridge19
theorem q11EdgeS003G028082P00LogP4_exact : (q11EdgeS003G028082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P00LogP4 := by
  have hBridge1 : q11EdgeS003G028082P00LogP4 = N3.frac (5138897670076245267796482697392880222662121029349664114355817121880431317051532161) (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761) := rfl
  have hBridge2 : q11EdgeS003G028082P00LogP3 = N3.frac (19193424881411582993552237045525189866671397742655702450234529) (610257096412092831369986544414693951468771344171413535717802052871329) := rfl
  have hBridge3 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt4 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge8 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge10 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge9.trans hBridge8
  have hInt11 : (610257096412092831369986544414693951468771344171413535717802052871329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19193424881411582993552237045525189866671397742655702450234529 : Int) * (267742609869130576609 : Int) * (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 : Int) = (5138897670076245267796482697392880222662121029349664114355817121880431317051532161 : Int) * 610257096412092831369986544414693951468771344171413535717802052871329 * 84821174051078005994209 := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogP3 * (q11EdgeS003G028082P00LogY ^ 2)) = N3.frac (5138897670076245267796482697392880222662121029349664114355817121880431317051532161) (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5138897670076245267796482697392880222662121029349664114355817121880431317051532161 : Int) * 51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 = (5138897670076245267796482697392880222662121029349664114355817121880431317051532161 : Int) * 51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 := rfl
  have hBridge19 : (q11EdgeS003G028082P00LogP3 * (q11EdgeS003G028082P00LogY ^ 2)) = q11EdgeS003G028082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 3 q11EdgeS003G028082P00LogP3 q11EdgeS003G028082P00LogP4 q11EdgeS003G028082P00LogP3_exact hBridge19
theorem q11EdgeS003G028082P00LogP5_exact : (q11EdgeS003G028082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P00LogP5 := by
  have hBridge1 : q11EdgeS003G028082P00LogP5 = N3.frac (1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049) (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049) := rfl
  have hBridge2 : q11EdgeS003G028082P00LogP4 = N3.frac (5138897670076245267796482697392880222662121029349664114355817121880431317051532161) (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761) := rfl
  have hBridge3 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt4 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge8 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge10 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge9.trans hBridge8
  have hInt11 : (51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5138897670076245267796482697392880222662121029349664114355817121880431317051532161 : Int) * (267742609869130576609 : Int) * (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 : Int) = (1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049 : Int) * 51762723390675617382331744329408215163349621812757472196334773575934648498278268201796133761 * 84821174051078005994209 := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogP4 * (q11EdgeS003G028082P00LogY ^ 2)) = N3.frac (1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049) (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049 : Int) * 4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 = (1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049 : Int) * 4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 := rfl
  have hBridge19 : (q11EdgeS003G028082P00LogP4 * (q11EdgeS003G028082P00LogY ^ 2)) = q11EdgeS003G028082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 4 q11EdgeS003G028082P00LogP4 q11EdgeS003G028082P00LogP5 q11EdgeS003G028082P00LogP4_exact hBridge19
theorem q11EdgeS003G028082P00LogP6_exact : (q11EdgeS003G028082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P00LogP6 := by
  have hBridge1 : q11EdgeS003G028082P00LogP6 = N3.frac (368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841) (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241) := rfl
  have hBridge2 : q11EdgeS003G028082P00LogP5 = N3.frac (1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049) (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049) := rfl
  have hBridge3 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hInt4 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge8 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge10 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge9.trans hBridge8
  have hInt11 : (4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1375901874036608232051747653016991874487222858805446202472919014529684316605977509176167489856837822049 : Int) * (267742609869130576609 : Int) * (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 : Int) = (368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841 : Int) * 4390574970078303215169697009041290165986812353765356958004273373206497254132556445387927797696478093864559155390049 * 84821174051078005994209 := rfl
  have hBridge15 : (q11EdgeS003G028082P00LogP5 * (q11EdgeS003G028082P00LogY ^ 2)) = N3.frac (368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841) (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841 : Int) * 372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 = (368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841 : Int) * 372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 := rfl
  have hBridge19 : (q11EdgeS003G028082P00LogP5 * (q11EdgeS003G028082P00LogY ^ 2)) = q11EdgeS003G028082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00LogY ^ 2) 5 q11EdgeS003G028082P00LogP5 q11EdgeS003G028082P00LogP6 q11EdgeS003G028082P00LogP5_exact hBridge19
def q11EdgeS003G028082P00LogPositive : QI := ⟨((25748831463 : Rat) / 17179869184), ((823962606817 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082P00LogPositive_exact : logPos q11EdgeS003G028082P00LogArgument q11EdgeS003G028082P00LogK = q11EdgeS003G028082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P00LogArgument q11EdgeS003G028082P00LogK q11EdgeS003G028082P00LogDown q11EdgeS003G028082P00LogUp q11EdgeS003G028082P00LogY q11EdgeS003G028082P00LogH0 q11EdgeS003G028082P00LogP6 q11EdgeS003G028082P00LogPositive
    q11EdgeS003G028082P00LogDown_exact q11EdgeS003G028082P00LogUp_exact q11EdgeS003G028082P00LogY_exact q11EdgeS003G028082P00LogH0_exact q11EdgeS003G028082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P00LogDown = N3.frac (153801795825) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G028082P00LogUp = N3.frac (1230414366601) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P00LogY = N3.frac (16362842353) (291240749297) := rfl
  have hBridge7 : q11EdgeS003G028082P00LogH0 = N3.frac (1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572) (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435) := rfl
  have hBridge8 : q11EdgeS003G028082P00LogP6 = N3.frac (368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841) (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (153801795825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153801795824 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (291240749297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291240749296 rfl
  have hInt15 : (0 : Int) * 291240749297 ≤ (16362842353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16362842353 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G028082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16362842353 : Int) * (1384489081960847658842862483419283429936044925002200870874084207493845642189671261583121352692317670417620110990005572 : Int) * (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 : Int) = (22654176587575046359894885215447811164268623980136721028151949200468737460865636578179239899772506155239729549571823933227590916 : Int) * 291240749297 * 1383031115574665512778454557848006402285845891436087441771346112560046635051755280297197256274390599567336133947865435 := rfl
  have hBridge21 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0) = N3.frac (22654176587575046359894885215447811164268623980136721028151949200468737460865636578179239899772506155239729549571823933227590916) (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (22654176587575046359894885215447811164268623980136721028151949200468737460865636578179239899772506155239729549571823933227590916 : Int) * (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 : Int) = (45308353175150092719789770430895622328537247960273442056303898400937474921731273156358479799545012310479459099143647866455181832 : Int) * 1 * 402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) = N3.frac (45308353175150092719789770430895622328537247960273442056303898400937474921731273156358479799545012310479459099143647866455181832) (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (108462051945082703916354350079251796301638644595298976486750966392625900903827423778414702430855094102742288523133119811627904326501531418417071702577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16362842353 : Int) * (368387558678389238699253338726167638599830191728756549135904439700704051680011022340645870761618833985310600979847103851841 : Int) * (108462051945082703916354350079251796301638644595298976486750966392625900903827423778414702430855094102742288523133119811627904326501531418417071702577 : Int) = (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873 : Int) * 291240749297 * 372413723721318365278351881973704467280601650330738183682262559484744082761778748200398338542031381589940108933454595182324193093430226241 := rfl
  have hBridge31 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) = N3.frac (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873) (108462051945082703916354350079251796301638644595298976486750966392625900903827423778414702430855094102742288523133119811627904326501531418417071702577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (291240749297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16362842353 : Int) * (16362842353 : Int) * (84821174051078005994209 : Int) = (267742609869130576609 : Int) * 291240749297 * 291240749297 := rfl
  have hBridge36 : (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) = N3.frac (267742609869130576609) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G028082P00LogY ^ 2) = (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogY) := pow_two q11EdgeS003G028082P00LogY
  have hBridge38 : (q11EdgeS003G028082P00LogY ^ 2) = N3.frac (267742609869130576609) (84821174051078005994209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 84821174051078005994209 - (267742609869130576609 : Int) * 1) * (84821174051078005994209 : Int) = (84553431441208875417600 : Int) * 1 * 84821174051078005994209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2)) = N3.frac (84553431441208875417600) (84821174051078005994209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (108462051945082703916354350079251796301638644595298976486750966392625900903827423778414702430855094102742288523133119811627904326501531418417071702577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (84821174051078005994209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (108119685629308174965773948647111008426917667625209959579879312740550723213220912599570905176049258595671973612003903596891117069142283679613897932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (84553431441208875417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873 : Int) * 84821174051078005994209 * (108119685629308174965773948647111008426917667625209959579879312740550723213220912599570905176049258595671973612003903596891117069142283679613897932800 : Int) = (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873 : Int) * 108462051945082703916354350079251796301638644595298976486750966392625900903827423778414702430855094102742288523133119811627904326501531418417071702577 * (84553431441208875417600 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))) = N3.frac (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873) (108119685629308174965773948647111008426917667625209959579879312740550723213220912599570905176049258595671973612003903596891117069142283679613897932800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (108119685629308174965773948647111008426917667625209959579879312740550723213220912599570905176049258595671973612003903596891117069142283679613897932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873 : Int) * (54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 : Int) = (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873 : Int) * 1 * 108119685629308174965773948647111008426917667625209959579879312740550723213220912599570905176049258595671973612003903596891117069142283679613897932800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2)))) = N3.frac (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873) (54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G028082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G028082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G028082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G028082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1230414366601 : Int) * 137438953472 - (153801795825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G028082P00LogUp - q11EdgeS003G028082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1230414366600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (153801795825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1230414366600 : Int) = (1 : Int) * 1099511627776 * (153801795825 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G028082P00LogUp - q11EdgeS003G028082P00LogDown) / q11EdgeS003G028082P00LogDown) = N3.frac (1) (1230414366600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (378418899702578612380208820264888529494211836688234858529577594591927531246273194098498168116172405084851907642013662589118909741997992878648642764800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((45308353175150092719789770430895622328537247960273442056303898400937474921731273156358479799545012310479459099143647866455181832 : Int) * 54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 - (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873 : Int) * 402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195) * (378418899702578612380208820264888529494211836688234858529577594591927531246273194098498168116172405084851907642013662589118909741997992878648642764800 : Int) = (42566408154545867036680115990874423667748815395660130369191270082859861692650588100513100782918621729676724129583441509482094433762611345933680947369 : Int) * 402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 * 54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) = N3.frac (42566408154545867036680115990874423667748815395660130369191270082859861692650588100513100782918621729676724129583441509482094433762611345933680947369) (378418899702578612380208820264888529494211836688234858529577594591927531246273194098498168116172405084851907642013662589118909741997992878648642764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G028082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (378418899702578612380208820264888529494211836688234858529577594591927531246273194098498168116172405084851907642013662589118909741997992878648642764800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7217767709781238792041946797654886808284985288395592852202941791380453705716575509996379244159172155091322090950272800238016314353904588292096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((42566408154545867036680115990874423667748815395660130369191270082859861692650588100513100782918621729676724129583441509482094433762611345933680947369 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 378418899702578612380208820264888529494211836688234858529577594591927531246273194098498168116172405084851907642013662589118909741997992878648642764800) * (7217767709781238792041946797654886808284985288395592852202941791380453705716575509996379244159172155091322090950272800238016314353904588292096000000000000000000000 : Int) = (10817840479916077625320280454832995749566258093626067121773103017689411077275424628576605878980506170808371121651779406131376852288336458410300872007785799780389189 : Int) * 378418899702578612380208820264888529494211836688234858529577594591927531246273194098498168116172405084851907642013662589118909741997992878648642764800 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) + ((q11EdgeS003G028082P00LogK : Rat) * L2.lo)) = N3.frac (10817840479916077625320280454832995749566258093626067121773103017689411077275424628576605878980506170808371121651779406131376852288336458410300872007785799780389189) (7217767709781238792041946797654886808284985288395592852202941791380453705716575509996379244159172155091322090950272800238016314353904588292096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (126139633234192870793402940088296176498070612229411619509859198197309177082091064699499389372057468361617302547337887529706303247332664292882880921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((45308353175150092719789770430895622328537247960273442056303898400937474921731273156358479799545012310479459099143647866455181832 : Int) * 54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 + (6027867547461020140807569160385190906259299079827407950227102718895414900748385159862349447472781023577316081572925490371293351821873 : Int) * 402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195) * (126139633234192870793402940088296176498070612229411619509859198197309177082091064699499389372057468361617302547337887529706303247332664292882880921600 : Int) = (14188802718181983808941926815052131657905686929444272666459462555523721624029550878773903753436953267522996249505923863969078818239825514680202151197 : Int) * 402795018401031390691741833785318216439382970999315021927498698766316084897736712208831989766366052850044059657239488023126849195 * 54059842814654087482886974323555504213458833812604979789939656370275361606610456299785452588024629297835986806001951798445558534571141839806948966400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) = N3.frac (14188802718181983808941926815052131657905686929444272666459462555523721624029550878773903753436953267522996249505923863969078818239825514680202151197) (126139633234192870793402940088296176498070612229411619509859198197309177082091064699499389372057468361617302547337887529706303247332664292882880921600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (126139633234192870793402940088296176498070612229411619509859198197309177082091064699499389372057468361617302547337887529706303247332664292882880921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1230414366600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4790112654463020409876061016011247208787491603648542513032627779644652294256622710107571748305979811200657058759666615052138097999974593400615731200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14188802718181983808941926815052131657905686929444272666459462555523721624029550878773903753436953267522996249505923863969078818239825514680202151197 : Int) * 1230414366600 + (1 : Int) * 126139633234192870793402940088296176498070612229411619509859198197309177082091064699499389372057468361617302547337887529706303247332664292882880921600) * (4790112654463020409876061016011247208787491603648542513032627779644652294256622710107571748305979811200657058759666615052138097999974593400615731200 : Int) = (538815293099411461506428496291859694448475896616443995889428534643134587228765241542265349136661791747635916935399183196320948812368312954555184761 : Int) * 126139633234192870793402940088296176498070612229411619509859198197309177082091064699499389372057468361617302547337887529706303247332664292882880921600 * 1230414366600 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) + ((q11EdgeS003G028082P00LogUp - q11EdgeS003G028082P00LogDown) / q11EdgeS003G028082P00LogDown)) = N3.frac (538815293099411461506428496291859694448475896616443995889428534643134587228765241542265349136661791747635916935399183196320948812368312954555184761) (4790112654463020409876061016011247208787491603648542513032627779644652294256622710107571748305979811200657058759666615052138097999974593400615731200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G028082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4790112654463020409876061016011247208787491603648542513032627779644652294256622710107571748305979811200657058759666615052138097999974593400615731200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (91364148225078972051163883514618820358037788460703706989910655587094350705273107721473154989356609558118001151269275952379953346251956813824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((538815293099411461506428496291859694448475896616443995889428534643134587228765241542265349136661791747635916935399183196320948812368312954555184761 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4790112654463020409876061016011247208787491603648542513032627779644652294256622710107571748305979811200657058759666615052138097999974593400615731200) * (91364148225078972051163883514618820358037788460703706989910655587094350705273107721473154989356609558118001151269275952379953346251956813824000000000000000000000 : Int) = (136934689619265131171860632818182406117234201169719230139787811887996730539765853866680210733839437782833591293963239380408587649128889062943373771029073045291989 : Int) * 4790112654463020409876061016011247208787491603648542513032627779644652294256622710107571748305979811200657058759666615052138097999974593400615731200 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) + ((q11EdgeS003G028082P00LogUp - q11EdgeS003G028082P00LogDown) / q11EdgeS003G028082P00LogDown)) + ((q11EdgeS003G028082P00LogK : Rat) * L2.hi)) = N3.frac (136934689619265131171860632818182406117234201169719230139787811887996730539765853866680210733839437782833591293963239380408587649128889062943373771029073045291989) (91364148225078972051163883514618820358037788460703706989910655587094350705273107721473154989356609558118001151269275952379953346251956813824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7217767709781238792041946797654886808284985288395592852202941791380453705716575509996379244159172155091322090950272800238016314353904588292096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1647925213632 : Int) * 7217767709781238792041946797654886808284985288395592852202941791380453705716575509996379244159172155091322090950272800238016314353904588292096000000000000000000000 ≤ (10817840479916077625320280454832995749566258093626067121773103017689411077275424628576605878980506170808371121651779406131376852288336458410300872007785799780389189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6232233327743398207657182688272673570847189831954656934727146791834099493621518433573141346792032535909654461472862488076443171279530250140126062073740520182513664 rfl
  have hInt114 : (10817840479916077625320280454832995749566258093626067121773103017689411077275424628576605878980506170808371121651779406131376852288336458410300872007785799780389189 : Int) * 1099511627776 < ((1647925213632 : Int)+1) * 7217767709781238792041946797654886808284985288395592852202941791380453705716575509996379244159172155091322090950272800238016314353904588292096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985534382037840584384764109382213237437795456440935917475794999546354212095057076423237897367139619181667629477410312161573143074374338151969937926259479817486335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) + ((q11EdgeS003G028082P00LogK : Rat) * L2.lo))) = N3.frac (1647925213632) 1099511627776 := root129_rdn_cert (1647925213632 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (91364148225078972051163883514618820358037788460703706989910655587094350705273107721473154989356609558118001151269275952379953346251956813824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1647925213634 : Int)-1) * 91364148225078972051163883514618820358037788460703706989910655587094350705273107721473154989356609558118001151269275952379953346251956813824000000000000000000000 < (136934689619265131171860632818182406117234201169719230139787811887996730539765853866680210733839437782833591293963239380408587649128889062943373771029073045291989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69191277980363849411037182562604317345015405024104588271026067829394821337631395900497075545861576729061930524027737154044809758187009034767614649400198602686463 rfl
  have hInt118 : (136934689619265131171860632818182406117234201169719230139787811887996730539765853866680210733839437782833591293963239380408587649128889062943373771029073045291989 : Int) * 1099511627776 ≤ (1647925213634 : Int) * 91364148225078972051163883514618820358037788460703706989910655587094350705273107721473154989356609558118001151269275952379953346251956813824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22172870244715122640126700952014503013022383436599118718884587757699529367641711820976079443495032829056070627241538798335143588064947779056385350599801397313536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) + ((q11EdgeS003G028082P00LogUp - q11EdgeS003G028082P00LogDown) / q11EdgeS003G028082P00LogDown)) + ((q11EdgeS003G028082P00LogK : Rat) * L2.hi))) = N3.frac (1647925213634) 1099511627776 := root129_rup_cert (1647925213634 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G028082P00LogPositive.lo = N3.frac (25748831463) (17179869184) := rfl
  have hBridge121 : q11EdgeS003G028082P00LogPositive.hi = N3.frac (823962606817) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1647925213632 : Int) * 17179869184 = (25748831463 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) + ((q11EdgeS003G028082P00LogK : Rat) * L2.lo))) = q11EdgeS003G028082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1647925213634 : Int) * 549755813888 = (823962606817 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P00LogY * q11EdgeS003G028082P00LogP6) / ((1 : Rat) - (q11EdgeS003G028082P00LogY ^ 2))))) + ((q11EdgeS003G028082P00LogUp - q11EdgeS003G028082P00LogDown) / q11EdgeS003G028082P00LogDown)) + ((q11EdgeS003G028082P00LogK : Rat) * L2.hi))) = q11EdgeS003G028082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G028082P00LogValue : QI := ⟨((25748831463 : Rat) / 17179869184), ((823962606817 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082P00LogValue_exact : logI q11EdgeS003G028082P00LogArgument = q11EdgeS003G028082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P00LogArgument q11EdgeS003G028082P00LogK q11EdgeS003G028082P00LogPositive q11EdgeS003G028082P00LogValue q11EdgeS003G028082P00LogK_exact q11EdgeS003G028082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P00LogArgument = N3.frac (190401442592500647086871356583403012128481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (190401442592500647086871356583403012128481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190401442592500647086871356583403012128480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P00LogPositive.lo = N3.frac (25748831463) (17179869184) := rfl
  have hBridge10 : q11EdgeS003G028082P00LogPositive.hi = N3.frac (823962606817) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G028082P00LogValue.lo = N3.frac (25748831463) (17179869184) := rfl
  have hBridge12 : q11EdgeS003G028082P00LogValue.hi = N3.frac (823962606817) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25748831463 : Int) * 17179869184 = (25748831463 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS003G028082P00LogPositive.lo = q11EdgeS003G028082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (823962606817 : Int) * 549755813888 = (823962606817 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G028082P00LogPositive.hi = q11EdgeS003G028082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P00AtanMagnitude : Rat := ((428781528423565906191 : Rat) / 80918746130000000000)
def q11EdgeS003G028082P00AtanReduced : Rat := ((80918746130000000000 : Rat) / 428781528423565906191)
def q11EdgeS003G028082P00AtanRatio : Rat := ((-6182737876680347423 : Rat) / 105649697636721389692)
def q11EdgeS003G028082P00AtanDown : Rat := ((-16086161009 : Rat) / 274877906944)
def q11EdgeS003G028082P00AtanUp : Rat := ((-64344644035 : Rat) / 1099511627776)
def q11EdgeS003G028082P00AtanIndex : Nat := 1
theorem q11EdgeS003G028082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P00AtanArgument = q11EdgeS003G028082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P00AtanArgument = N3.frac (428781528423565906191) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (428781528423565906191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428781528423565906191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P00AtanMagnitude = N3.frac (428781528423565906191) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (428781528423565906191 : Int) * 80918746130000000000 = (428781528423565906191 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082P00AtanArgument = q11EdgeS003G028082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P00AtanMagnitude = q11EdgeS003G028082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P00AtanMagnitude = N3.frac (428781528423565906191) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (428781528423565906191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347862782293565906190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (428781528423565906191 : Int) = (80918746130000000000 : Int) * 1 * (428781528423565906191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P00AtanMagnitude) = N3.frac (80918746130000000000) (428781528423565906191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P00AtanReduced = N3.frac (80918746130000000000) (428781528423565906191) := rfl
  have hInt14 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 428781528423565906191 = (80918746130000000000 : Int) * 428781528423565906191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P00AtanMagnitude) = q11EdgeS003G028082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P00AtanIndex_exact : atIdx q11EdgeS003G028082P00AtanReduced = q11EdgeS003G028082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P00AtanReduced = N3.frac (80918746130000000000) (428781528423565906191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (428781528423565906191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428781528423565906190 rfl
  have hInt12 : (1 : Int) * 428781528423565906191 ≤ (80918746130000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218568440616434093809 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (428781528423565906191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428781528423565906190 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (80918746130000000000 : Int) * 8 < (3 : Int) * 428781528423565906191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638994616230697718572 rfl
  have hBridge25 : q11EdgeS003G028082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P00AtanIndex]
theorem q11EdgeS003G028082P00AtanRatio_exact : (q11EdgeS003G028082P00AtanReduced - (q11EdgeS003G028082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P00AtanReduced * ((q11EdgeS003G028082P00AtanIndex : Rat) / 4)) = q11EdgeS003G028082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P00AtanReduced = N3.frac (80918746130000000000) (428781528423565906191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1715126113694263624764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 4 - (1 : Int) * 428781528423565906191) * (1715126113694263624764 : Int) = (-105106543903565906191 : Int) * 428781528423565906191 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P00AtanReduced - ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-105106543903565906191) (1715126113694263624764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (1 : Int) * (428781528423565906191 : Int) = (20229686532500000000 : Int) * 428781528423565906191 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P00AtanReduced * ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (20229686532500000000) (428781528423565906191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 428781528423565906191 + (20229686532500000000 : Int) * 1) * (428781528423565906191 : Int) = (449011214956065906191 : Int) * 1 * 428781528423565906191 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P00AtanReduced * ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (449011214956065906191) (428781528423565906191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1715126113694263624764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (428781528423565906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105649697636721389692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449011214956065906191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-105106543903565906191 : Int) * 428781528423565906191 * (105649697636721389692 : Int) = (-6182737876680347423 : Int) * 1715126113694263624764 * (449011214956065906191 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P00AtanReduced - ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P00AtanReduced * ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6182737876680347423) (105649697636721389692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P00AtanRatio = N3.frac (-6182737876680347423) (105649697636721389692) := rfl
  have hInt35 : (105649697636721389692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (105649697636721389692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6182737876680347423 : Int) * 105649697636721389692 = (-6182737876680347423 : Int) * 105649697636721389692 := rfl
  have hBridge38 : ((q11EdgeS003G028082P00AtanReduced - ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P00AtanReduced * ((q11EdgeS003G028082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P00AtanDown_exact : rdn q11EdgeS003G028082P00AtanRatio = q11EdgeS003G028082P00AtanDown := by
  have hBridge1 : q11EdgeS003G028082P00AtanRatio = N3.frac (-6182737876680347423) (105649697636721389692) := rfl
  have hInt2 : 0 < (105649697636721389692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64344644036 : Int) * 105649697636721389692 ≤ (-6182737876680347423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44729515547042855664 rfl
  have hInt4 : (-6182737876680347423 : Int) * 1099511627776 < ((-64344644036 : Int)+1) * 105649697636721389692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60920182089678534027 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P00AtanRatio) = N3.frac (-64344644036) 1099511627776 := root129_rdn_cert (-64344644036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64344644036 : Int) * 274877906944 = (-16086161009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P00AtanRatio) = q11EdgeS003G028082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P00AtanUp_exact : rup q11EdgeS003G028082P00AtanRatio = q11EdgeS003G028082P00AtanUp := by
  have hBridge1 : q11EdgeS003G028082P00AtanRatio = N3.frac (-6182737876680347423) (105649697636721389692) := rfl
  have hInt2 : 0 < (105649697636721389692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64344644035 : Int)-1) * 105649697636721389692 < (-6182737876680347423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44729515547042855663 rfl
  have hInt4 : (-6182737876680347423 : Int) * 1099511627776 ≤ (-64344644035 : Int) * 105649697636721389692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60920182089678534028 rfl
  have hBridge5 : (rup q11EdgeS003G028082P00AtanRatio) = N3.frac (-64344644035) 1099511627776 := root129_rup_cert (-64344644035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P00AtanUp = N3.frac (-64344644035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64344644035 : Int) * 1099511627776 = (-64344644035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P00AtanRatio) = q11EdgeS003G028082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P00AtanH0 : Rat := ((8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G028082P00AtanH1 : Rat := ((37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G028082P00AtanH2 : Rat := ((298202575147724574515042470139397379564152668211806568016102139019784933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G028082P00AtanH3 : Rat := ((563688823945253156302047097774405605893156057215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G028082P00AtanH4 : Rat := ((828807619800990310527767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G028082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P00AtanP1 : Rat := ((258764576007471898081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G028082P00AtanP2 : Rat := ((66959105796326701077746186572932851482561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G028082P00AtanP3 : Rat := ((17326644621225932775966784458793734753615233498670405540865441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G028082P00AtanP4 : Rat := ((4483521849043672017673054989539331464693111893704804724521178832630300255687118721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G028082P00AtanP5 : Rat := ((1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G028082P00AtanP6 : Rat := ((300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G028082P00AtanH6_exact : hsum (-q11EdgeS003G028082P00AtanDown ^ 2) 6 0 = q11EdgeS003G028082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge8 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (-258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P00AtanH5_exact : hsum (-q11EdgeS003G028082P00AtanDown ^ 2) 5 1 = q11EdgeS003G028082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge8 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (-258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-258764576007471898081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH6)) = q11EdgeS003G028082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P00AtanDown ^ 2) 5 0 q11EdgeS003G028082P00AtanH6 q11EdgeS003G028082P00AtanH5 q11EdgeS003G028082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eb11dfefdfb0c5f4 : q11EdgeS003G028082P00AtanH4 = N3.frac (828807619800990310527767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanH4_exact : hsum (-q11EdgeS003G028082P00AtanDown ^ 2) 4 2 = q11EdgeS003G028082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge8 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (-258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P00AtanH4 = N3.frac (828807619800990310527767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb11dfefdfb0c5f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-258764576007471898081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-258764576007471898081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH5) = N3.frac (-258764576007471898081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-258764576007471898081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828807619800990310527767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH5)) = N3.frac (828807619800990310527767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828807619800990310527767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828807619800990310527767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH5)) = q11EdgeS003G028082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P00AtanDown ^ 2) 4 1 q11EdgeS003G028082P00AtanH5 q11EdgeS003G028082P00AtanH4 q11EdgeS003G028082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c66d6d511e12d81f : q11EdgeS003G028082P00AtanH3 = N3.frac (563688823945253156302047097774405605893156057215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanH3_exact : hsum (-q11EdgeS003G028082P00AtanDown ^ 2) 3 3 = q11EdgeS003G028082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge8 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (-258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P00AtanH3 = N3.frac (563688823945253156302047097774405605893156057215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c66d6d511e12d81f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P00AtanH4 = N3.frac (828807619800990310527767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb11dfefdfb0c5f4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-258764576007471898081 : Int) * (828807619800990310527767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-214466052329565228147735161084924016344515127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH4) = N3.frac (-214466052329565228147735161084924016344515127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-214466052329565228147735161084924016344515127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563688823945253156302047097774405605893156057215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH4)) = N3.frac (563688823945253156302047097774405605893156057215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563688823945253156302047097774405605893156057215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563688823945253156302047097774405605893156057215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH4)) = q11EdgeS003G028082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P00AtanDown ^ 2) 3 2 q11EdgeS003G028082P00AtanH4 q11EdgeS003G028082P00AtanH3 q11EdgeS003G028082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_466310cf79878b1d : q11EdgeS003G028082P00AtanH2 = N3.frac (298202575147724574515042470139397379564152668211806568016102139019784933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanH2_exact : hsum (-q11EdgeS003G028082P00AtanDown ^ 2) 2 4 = q11EdgeS003G028082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge8 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (-258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P00AtanH2 = N3.frac (298202575147724574515042470139397379564152668211806568016102139019784933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_466310cf79878b1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P00AtanH3 = N3.frac (563688823945253156302047097774405605893156057215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c66d6d511e12d81f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-258764576007471898081 : Int) * (563688823945253156302047097774405605893156057215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-145862699528343905645078629095257069027197829064659930874938284704415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH3) = N3.frac (-145862699528343905645078629095257069027197829064659930874938284704415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-145862699528343905645078629095257069027197829064659930874938284704415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298202575147724574515042470139397379564152668211806568016102139019784933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH3)) = N3.frac (298202575147724574515042470139397379564152668211806568016102139019784933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298202575147724574515042470139397379564152668211806568016102139019784933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298202575147724574515042470139397379564152668211806568016102139019784933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH3)) = q11EdgeS003G028082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P00AtanDown ^ 2) 2 3 q11EdgeS003G028082P00AtanH3 q11EdgeS003G028082P00AtanH2 q11EdgeS003G028082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe47c5a7d563f87b : q11EdgeS003G028082P00AtanH1 = N3.frac (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanH1_exact : hsum (-q11EdgeS003G028082P00AtanDown ^ 2) 1 5 = q11EdgeS003G028082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge8 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (-258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P00AtanH1 = N3.frac (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fe47c5a7d563f87b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P00AtanH2 = N3.frac (298202575147724574515042470139397379564152668211806568016102139019784933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_466310cf79878b1d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-258764576007471898081 : Int) * (298202575147724574515042470139397379564152668211806568016102139019784933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-77164262922437226138160911947449311156697093071958625704704658373250413348575334261915413573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH2) = N3.frac (-77164262922437226138160911947449311156697093071958625704704658373250413348575334261915413573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-77164262922437226138160911947449311156697093071958625704704658373250413348575334261915413573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH2)) = N3.frac (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH2)) = q11EdgeS003G028082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P00AtanDown ^ 2) 1 4 q11EdgeS003G028082P00AtanH2 q11EdgeS003G028082P00AtanH1 q11EdgeS003G028082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02adc203b60a8ff9 : q11EdgeS003G028082P00AtanH0 = N3.frac (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanH0_exact : hsum (-q11EdgeS003G028082P00AtanDown ^ 2) 0 6 = q11EdgeS003G028082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge8 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (-258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P00AtanH0 = N3.frac (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02adc203b60a8ff9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P00AtanH1 = N3.frac (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fe47c5a7d563f87b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-258764576007471898081 : Int) * (37567260579738865648102715409857859105074438821874543286051170845695716006277886996007268094907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9721076255678340502386442135197710632154132676110279795403994238991810554890667734234963149295139175572388139173467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH1) = N3.frac (-9721076255678340502386442135197710632154132676110279795403994238991810554890667734234963149295139175572388139173467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9721076255678340502386442135197710632154132676110279795403994238991810554890667734234963149295139175572388139173467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH1)) = N3.frac (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P00AtanDown ^ 2)) * q11EdgeS003G028082P00AtanH1)) = q11EdgeS003G028082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P00AtanDown ^ 2) 0 5 q11EdgeS003G028082P00AtanH1 q11EdgeS003G028082P00AtanH0 q11EdgeS003G028082P00AtanH1_exact hBridge33
theorem q11EdgeS003G028082P00AtanP0_exact : (q11EdgeS003G028082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f499ca3020af2ebb : q11EdgeS003G028082P00AtanP1 = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanP1_exact : (q11EdgeS003G028082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P00AtanP1 = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f499ca3020af2ebb
  have hBridge2 : q11EdgeS003G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge10 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (258764576007471898081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00AtanP0 * (q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258764576007471898081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (258764576007471898081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P00AtanP0 * (q11EdgeS003G028082P00AtanDown ^ 2)) = q11EdgeS003G028082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00AtanDown ^ 2) 0 q11EdgeS003G028082P00AtanP0 q11EdgeS003G028082P00AtanP1 q11EdgeS003G028082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_20b0235a8b472a75 : q11EdgeS003G028082P00AtanP2 = N3.frac (66959105796326701077746186572932851482561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanP2_exact : (q11EdgeS003G028082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P00AtanP2 = N3.frac (66959105796326701077746186572932851482561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_20b0235a8b472a75
  have hBridge2 : q11EdgeS003G028082P00AtanP1 = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f499ca3020af2ebb
  have hBridge3 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge10 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258764576007471898081 : Int) * (258764576007471898081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (66959105796326701077746186572932851482561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00AtanP1 * (q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (66959105796326701077746186572932851482561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66959105796326701077746186572932851482561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (66959105796326701077746186572932851482561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P00AtanP1 * (q11EdgeS003G028082P00AtanDown ^ 2)) = q11EdgeS003G028082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00AtanDown ^ 2) 1 q11EdgeS003G028082P00AtanP1 q11EdgeS003G028082P00AtanP2 q11EdgeS003G028082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_234606406958df64 : q11EdgeS003G028082P00AtanP3 = N3.frac (17326644621225932775966784458793734753615233498670405540865441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanP3_exact : (q11EdgeS003G028082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P00AtanP3 = N3.frac (17326644621225932775966784458793734753615233498670405540865441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_234606406958df64
  have hBridge2 : q11EdgeS003G028082P00AtanP2 = N3.frac (66959105796326701077746186572932851482561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_20b0235a8b472a75
  have hBridge3 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge10 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66959105796326701077746186572932851482561 : Int) * (258764576007471898081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17326644621225932775966784458793734753615233498670405540865441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00AtanP2 * (q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (17326644621225932775966784458793734753615233498670405540865441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17326644621225932775966784458793734753615233498670405540865441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17326644621225932775966784458793734753615233498670405540865441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P00AtanP2 * (q11EdgeS003G028082P00AtanDown ^ 2)) = q11EdgeS003G028082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00AtanDown ^ 2) 2 q11EdgeS003G028082P00AtanP2 q11EdgeS003G028082P00AtanP3 q11EdgeS003G028082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f59ac845c95a507 : q11EdgeS003G028082P00AtanP4 = N3.frac (4483521849043672017673054989539331464693111893704804724521178832630300255687118721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanP4_exact : (q11EdgeS003G028082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P00AtanP4 = N3.frac (4483521849043672017673054989539331464693111893704804724521178832630300255687118721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5f59ac845c95a507
  have hBridge2 : q11EdgeS003G028082P00AtanP3 = N3.frac (17326644621225932775966784458793734753615233498670405540865441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_234606406958df64
  have hBridge3 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge10 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17326644621225932775966784458793734753615233498670405540865441 : Int) * (258764576007471898081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4483521849043672017673054989539331464693111893704804724521178832630300255687118721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00AtanP3 * (q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (4483521849043672017673054989539331464693111893704804724521178832630300255687118721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4483521849043672017673054989539331464693111893704804724521178832630300255687118721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4483521849043672017673054989539331464693111893704804724521178832630300255687118721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P00AtanP3 * (q11EdgeS003G028082P00AtanDown ^ 2)) = q11EdgeS003G028082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00AtanDown ^ 2) 3 q11EdgeS003G028082P00AtanP3 q11EdgeS003G028082P00AtanP4 q11EdgeS003G028082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d58c2e55c55538a3 : q11EdgeS003G028082P00AtanP5 = N3.frac (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanP5_exact : (q11EdgeS003G028082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P00AtanP5 = N3.frac (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d58c2e55c55538a3
  have hBridge2 : q11EdgeS003G028082P00AtanP4 = N3.frac (4483521849043672017673054989539331464693111893704804724521178832630300255687118721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5f59ac845c95a507
  have hBridge3 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge10 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4483521849043672017673054989539331464693111893704804724521178832630300255687118721 : Int) * (258764576007471898081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00AtanP4 * (q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P00AtanP4 * (q11EdgeS003G028082P00AtanDown ^ 2)) = q11EdgeS003G028082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00AtanDown ^ 2) 4 q11EdgeS003G028082P00AtanP4 q11EdgeS003G028082P00AtanP5 q11EdgeS003G028082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb21ccaad596bb70 : q11EdgeS003G028082P00AtanP6 = N3.frac (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanP6_exact : (q11EdgeS003G028082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P00AtanP6 = N3.frac (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bb21ccaad596bb70
  have hBridge2 : q11EdgeS003G028082P00AtanP5 = N3.frac (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d58c2e55c55538a3
  have hBridge3 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16086161009 : Int) * (-16086161009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (258764576007471898081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P00AtanDown ^ 2) = (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanDown) := pow_two q11EdgeS003G028082P00AtanDown
  have hBridge10 : (q11EdgeS003G028082P00AtanDown ^ 2) = N3.frac (258764576007471898081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1160176630288022213436223565626874239446518475140144245716010850047384140178957025164149687707859074401 : Int) * (258764576007471898081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P00AtanP5 * (q11EdgeS003G028082P00AtanDown ^ 2)) = N3.frac (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P00AtanP5 * (q11EdgeS003G028082P00AtanDown ^ 2)) = q11EdgeS003G028082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P00AtanDown ^ 2) 5 q11EdgeS003G028082P00AtanP5 q11EdgeS003G028082P00AtanP6 q11EdgeS003G028082P00AtanP5_exact hBridge19
def q11EdgeS003G028082P00AtanSeries : QI := ⟨((-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161 : Rat) / (45045 * 2 ^ 494)), ((-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G028082P00AtanShifted : QI := ⟨((40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G028082P00AtanPositive : QI := ⟨((304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G028082P00AtanValue : QI := ⟨((380505819493 : Rat) / 274877906944), ((761011638987 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8e3b764c8b9a0ea5 : q11EdgeS003G028082P00AtanSeries.lo = N3.frac (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6722cd748a649c96 : q11EdgeS003G028082P00AtanSeries.hi = N3.frac (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanSeries_exact : atser q11EdgeS003G028082P00AtanRatio = q11EdgeS003G028082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P00AtanRatio q11EdgeS003G028082P00AtanDown q11EdgeS003G028082P00AtanUp q11EdgeS003G028082P00AtanH0 q11EdgeS003G028082P00AtanP6 q11EdgeS003G028082P00AtanSeries
    q11EdgeS003G028082P00AtanDown_exact q11EdgeS003G028082P00AtanUp_exact q11EdgeS003G028082P00AtanH0_exact q11EdgeS003G028082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P00AtanDown = N3.frac (-16086161009) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G028082P00AtanUp = N3.frac (-64344644035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P00AtanH0 = N3.frac (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02adc203b60a8ff9
  have hBridge7 : q11EdgeS003G028082P00AtanP6 = N3.frac (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bb21ccaad596bb70
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16086161009 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16086161008 rfl
  have hBridge11 : q11EdgeS003G028082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-16086161009 : Int) * (8523275890651001063906793179552153654030426903084063014232148296117972310584974005300167072674219404286612986011646373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-137106788301139880941034973655138990191441128948015476308840195995318712246673646825338106905637697540746521276253608305248870357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanH0) = N3.frac (-137106788301139880941034973655138990191441128948015476308840195995318712246673646825338106905637697540746521276253608305248870357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G028082P00AtanDown) = N3.frac (16086161009) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16086161009) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16086161009 : Int) * (300212613830257547475876013654505778051595247087554742218074054019539590883976607054895508333162044016708320482635268124481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4829268443006263104634403098967462444058779453949543903421429022843677491009636339274574448718145854140315129473643511672286820561329 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G028082P00AtanDown) * q11EdgeS003G028082P00AtanP6) = N3.frac (4829268443006263104634403098967462444058779453949543903421429022843677491009636339274574448718145854140315129473643511672286820561329) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4829268443006263104634403098967462444058779453949543903421429022843677491009636339274574448718145854140315129473643511672286820561329 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4829268443006263104634403098967462444058779453949543903421429022843677491009636339274574448718145854140315129473643511672286820561329 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G028082P00AtanDown) * q11EdgeS003G028082P00AtanP6) / (13 : Rat)) = N3.frac (4829268443006263104634403098967462444058779453949543903421429022843677491009636339274574448718145854140315129473643511672286820561329) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-137106788301139880941034973655138990191441128948015476308840195995318712246673646825338106905637697540746521276253608305248870357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4829268443006263104634403098967462444058779453949543903421429022843677491009636339274574448718145854140315129473643511672286820561329 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanH0) - (((-q11EdgeS003G028082P00AtanDown) * q11EdgeS003G028082P00AtanP6) / (13 : Rat))) = N3.frac (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-137106788301139880941034973655138990191441128948015476308840195995318712246673646825338106905637697540746521276253608305248870357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4829268443006263104634403098967462444058779453949543903421429022843677491009636339274574448718145854140315129473643511672286820561329 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-134673448342619030605616935111646578768586519092167491584974338010752991462310902069775725058848754264851497936180226911231492510356468989013946635365191 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanH0) + (((-q11EdgeS003G028082P00AtanDown) * q11EdgeS003G028082P00AtanP6) / (13 : Rat))) = N3.frac (-134673448342619030605616935111646578768586519092167491584974338010752991462310902069775725058848754264851497936180226911231492510356468989013946635365191) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64344644035 : Int) * 274877906944 - (-16086161009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G028082P00AtanUp - q11EdgeS003G028082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-134673448342619030605616935111646578768586519092167491584974338010752991462310902069775725058848754264851497936180226911231492510356468989013946635365191 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanH0) + (((-q11EdgeS003G028082P00AtanDown) * q11EdgeS003G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P00AtanUp - q11EdgeS003G028082P00AtanDown)) = N3.frac (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G028082P00AtanSeries.lo = N3.frac (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e3b764c8b9a0ea5
  have hBridge53 : q11EdgeS003G028082P00AtanSeries.hi = N3.frac (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6722cd748a649c96
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanH0) - (((-q11EdgeS003G028082P00AtanDown) * q11EdgeS003G028082P00AtanP6) / (13 : Rat))) = q11EdgeS003G028082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G028082P00AtanDown * q11EdgeS003G028082P00AtanH0) + (((-q11EdgeS003G028082P00AtanDown) * q11EdgeS003G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P00AtanUp - q11EdgeS003G028082P00AtanDown)) = q11EdgeS003G028082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dd2d8bbc5b9ade63 : q11EdgeS003G028082P00AtanShifted.lo = N3.frac (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd5835379a589e34 : q11EdgeS003G028082P00AtanShifted.hi = N3.frac (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanShifted_exact : atanS q11EdgeS003G028082P00AtanReduced = q11EdgeS003G028082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P00AtanReduced q11EdgeS003G028082P00AtanRatio q11EdgeS003G028082P00AtanIndex q11EdgeS003G028082P00AtanSeries q11EdgeS003G028082P00AtanShifted
    q11EdgeS003G028082P00AtanIndex_exact q11EdgeS003G028082P00AtanRatio_exact q11EdgeS003G028082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P00AtanSeries.lo = N3.frac (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e3b764c8b9a0ea5
  have hBridge9 : q11EdgeS003G028082P00AtanSeries.hi = N3.frac (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6722cd748a649c96
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-134673448342619064072447245145049893884999994936682228912315953881092242172814030376460737755628585437652427552930996103615339762706004877961613125375161 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P00AtanSeries.lo) = N3.frac (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-134673448340523641784119615919019744149302348580170065979076082521128688996897020678859372453650144608569803228296415852943219871315440756670846015875911 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P00AtanSeries.hi) = N3.frac (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P00AtanShifted.lo = N3.frac (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd2d8bbc5b9ade63
  have hBridge21 : q11EdgeS003G028082P00AtanShifted.hi = N3.frac (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd5835379a589e34
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P00AtanSeries.lo) = q11EdgeS003G028082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P00AtanSeries.hi) = q11EdgeS003G028082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5d90c6bcdd3f461f : q11EdgeS003G028082P00AtanPositive.lo = N3.frac (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a08715caa1b05635 : q11EdgeS003G028082P00AtanPositive.hi = N3.frac (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P00AtanPositive_exact : atanP q11EdgeS003G028082P00AtanMagnitude = q11EdgeS003G028082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P00AtanMagnitude q11EdgeS003G028082P00AtanReduced q11EdgeS003G028082P00AtanShifted q11EdgeS003G028082P00AtanPositive
    q11EdgeS003G028082P00AtanReduced_exact q11EdgeS003G028082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P00AtanMagnitude = N3.frac (428781528423565906191) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (428781528423565906191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347862782293565906190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P00AtanShifted.lo = N3.frac (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd2d8bbc5b9ade63
  have hBridge24 : q11EdgeS003G028082P00AtanShifted.hi = N3.frac (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd5835379a589e34
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40982624546187351164055612439162762255277693651568262620449947644644821911366174066834123935420134978967247304563228616140129929821906945265556821312581620738218843497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P00AtanShifted.hi) = N3.frac (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40982624545987516121775850364317786479567740303819779148355189716741755171712768013055195308279736143262441216064615613898370846518026267804186773906964957252193559191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P00AtanShifted.lo) = N3.frac (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P00AtanPositive.lo = N3.frac (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d90c6bcdd3f461f
  have hBridge46 : q11EdgeS003G028082P00AtanPositive.hi = N3.frac (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a08715caa1b05635
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P00AtanShifted.hi) = q11EdgeS003G028082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P00AtanShifted.lo) = q11EdgeS003G028082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P00AtanValue_exact : atanI q11EdgeS003G028082P00AtanArgument = q11EdgeS003G028082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P00AtanArgument q11EdgeS003G028082P00AtanMagnitude q11EdgeS003G028082P00AtanPositive q11EdgeS003G028082P00AtanValue
    q11EdgeS003G028082P00AtanMagnitude_exact q11EdgeS003G028082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P00AtanArgument = N3.frac (428781528423565906191) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (428781528423565906191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428781528423565906191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P00AtanPositive.lo = N3.frac (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d90c6bcdd3f461f
  have hBridge10 : q11EdgeS003G028082P00AtanPositive.hi = N3.frac (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a08715caa1b05635
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1522023277972 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187425325736027624641064977880315254907764618625765591225323252551770210511435467879000446080600267088047060681317764501177199091975209654347016904117645503177601056768 rfl
  have hInt13 : (304148727676679913136126381818188970847065281695651540681358027031734995130160585387902078240493427668832554909312021818887785539880159467408389976216504017538789089943 : Int) * 1099511627776 < ((1522023277972 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32292117153009672331722595894736582971056636587271323603506005645612398824715067055873285813923163913350445744250612574331322883764697863812109623882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P00AtanPositive.lo) = N3.frac (1522023277972) 1099511627776 := root129_rdn_cert (1522023277972 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1522023277974 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187428836678606724971596434812026416545263688075684304999044475012184947893341065289917457261804222200051378069459224294772633170874605620756020257181535917718963748863 rfl
  have hInt17 : (304148727676879748179504731107479133107639172912275283342846891235703246443958137732667919914314579179211729657283251976136532155311882030247302633500820218615610006889 : Int) * 1099511627776 ≤ (1522023277974 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32288606210430572001191138963025421333557567137352609829784783185197661442809469644956274632719208801346128356109152780735888804865301897403106270818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G028082P00AtanPositive.hi) = N3.frac (1522023277974) 1099511627776 := root129_rup_cert (1522023277974 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P00AtanValue.lo = N3.frac (380505819493) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G028082P00AtanValue.hi = N3.frac (761011638987) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1522023277972 : Int) * 274877906944 = (380505819493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P00AtanPositive.lo) = q11EdgeS003G028082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1522023277974 : Int) * 549755813888 = (761011638987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P00AtanPositive.hi) = q11EdgeS003G028082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P00 : EV := ⟨⟨((24291168557 : Rat) / 1099511627776), ((1518198035 : Rat) / 68719476736)⟩, ⟨((25748831463 : Rat) / 34359738368), ((823962606817 : Rat) / 1099511627776)⟩, ⟨((380505819493 : Rat) / 274877906944), ((761011638987 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G028082P00AtU_exact : edge q11EdgeS003G028082P00U q11EdgeS003G028082Y = q11EdgeS003G028082P00 := by
  refine q11Edge082_exact q11EdgeS003G028082P00U q11EdgeS003G028082Y q11EdgeS003G028082P00LogArgument q11EdgeS003G028082P00AtanArgument q11EdgeS003G028082P00LogValue q11EdgeS003G028082P00AtanValue q11EdgeS003G028082P00
    q11EdgeS003G028082P00LogArgument_exact q11EdgeS003G028082P00AtanArgument_exact q11EdgeS003G028082P00LogValue_exact q11EdgeS003G028082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P00U = N3.frac (428781528423565906191) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (428781528423565906191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428781528423565906191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P00LogValue.lo = N3.frac (25748831463) (17179869184) := rfl
  have hBridge25 : q11EdgeS003G028082P00LogValue.hi = N3.frac (823962606817) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (25748831463 : Int) * (34359738368 : Int) = (25748831463 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.lo) = N3.frac (25748831463) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (823962606817 : Int) * (1099511627776 : Int) = (823962606817 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.hi) = N3.frac (823962606817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P00AtanValue.lo = N3.frac (380505819493) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G028082P00AtanValue.hi = N3.frac (761011638987) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((25748831463 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8610906905 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.lo) - (1 : Rat)) = N3.frac (-8610906905) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1417291498581149414129139712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (428781528423565906191 : Int) * (-8610906905 : Int) * (1417291498581149414129139712000 : Int) = (-738439564767787485268532829771 : Int) * 206243057412379045000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.lo) - (1 : Rat))) = N3.frac (-738439564767787485268532829771) (1417291498581149414129139712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (380505819493 : Int) * (88580718661321838383071232 : Int) = (48109459075846362987640625 : Int) * 41248611482475809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.lo) = N3.frac (48109459075846362987640625) (88580718661321838383071232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1417291498581149414129139712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1417291498581149414129139712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-738439564767787485268532829771 : Int) * 88580718661321838383071232 + (48109459075846362987640625 : Int) * 1417291498581149414129139712000) * (1417291498581149414129139712000 : Int) = (31311780445754322533717170229 : Int) * 1417291498581149414129139712000 * 88580718661321838383071232 := rfl
  have hBridge57 : ((q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.lo)) = N3.frac (31311780445754322533717170229) (1417291498581149414129139712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((823962606817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275549020959 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.hi) - (1 : Rat)) = N3.frac (-275549020959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (428781528423565906191 : Int) * (-275549020959 : Int) * (226766639772983906260662353920000 : Int) = (-118150330362417216114541686857169 : Int) * 206243057412379045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.hi) - (1 : Rat))) = N3.frac (-118150330362417216114541686857169) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (761011638987 : Int) * (177161437322643676766142464 : Int) = (96218918151819161516109375 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.hi) = N3.frac (96218918151819161516109375) (177161437322643676766142464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-118150330362417216114541686857169 : Int) * 177161437322643676766142464 + (96218918151819161516109375 : Int) * 226766639772983906260662353920000) * (226766639772983906260662353920000 : Int) = (5009884871911310626078313142831 : Int) * 226766639772983906260662353920000 * 177161437322643676766142464 := rfl
  have hBridge77 : ((q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.hi)) = N3.frac (5009884871911310626078313142831) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1417291498581149414129139712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (24291168557 : Int) * 1417291498581149414129139712000 ≤ (31311780445754322533717170229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38235275822752372893841096704 rfl
  have hInt80 : (31311780445754322533717170229 : Int) * 1099511627776 < ((24291168557 : Int)+1) * 1417291498581149414129139712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1379056222758397041235298615295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.lo))) = N3.frac (24291168557) 1099511627776 := root129_rdn_cert (24291168557 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (226766639772983906260662353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((24291168560 : Int)-1) * 226766639772983906260662353920000 < (5009884871911310626078313142831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201976845412927128869932793593855 rfl
  have hInt84 : (5009884871911310626078313142831 : Int) * 1099511627776 ≤ (24291168560 : Int) * 226766639772983906260662353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24789794360056777390729560326144 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.hi))) = N3.frac (24291168560) 1099511627776 := root129_rup_cert (24291168560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P00.g.lo = N3.frac (24291168557) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24291168557 : Int) * 1099511627776 = (24291168557 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.lo))) = q11EdgeS003G028082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P00.g.hi = N3.frac (1518198035) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24291168560 : Int) * 68719476736 = (1518198035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P00AtanValue.hi))) = q11EdgeS003G028082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P00.l.lo = N3.frac (25748831463) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (25748831463 : Int) * 34359738368 = (25748831463 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.lo) = q11EdgeS003G028082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P00.l.hi = N3.frac (823962606817) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (823962606817 : Int) * 1099511627776 = (823962606817 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P00LogValue.hi) = q11EdgeS003G028082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P00.a.lo = N3.frac (380505819493) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (380505819493 : Int) * 274877906944 = (380505819493 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G028082P00AtanValue.lo = q11EdgeS003G028082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P00.a.hi = N3.frac (761011638987) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (761011638987 : Int) * 549755813888 = (761011638987 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G028082P00AtanValue.hi = q11EdgeS003G028082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P00_exact : edge (q11EdgeS003G028082X - pinnedEdge 0) q11EdgeS003G028082Y = q11EdgeS003G028082P00 := by
  rw [q11EdgeS003G028082P00U_exact]
  exact q11EdgeS003G028082P00AtU_exact

end Li2Lean.P0.Q11Data
end
