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
def q11EdgeS003G028082F00U : Rat := ((583463821482850189941 : Rat) / 206243057412379045000)
def q11EdgeS003G028082F00LogArgument : Rat := ((346977874454622664797147555048059777583481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082F00AtanArgument : Rat := ((583463821482850189941 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082F00U_exact : q11EdgeS003G028082X + frequencyEdge 0 = q11EdgeS003G028082F00U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 2 + (1 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (583463821482850189941 : Int) * 206243057412379045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G028082X + frequencyEdge 0) = N3.frac (583463821482850189941) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082F00U = N3.frac (583463821482850189941) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (583463821482850189941 : Int) * 206243057412379045000 = (583463821482850189941 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X + frequencyEdge 0) = q11EdgeS003G028082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082F00LogArgument_exact : q11EdgeS003G028082F00U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082F00LogArgument := by
  have hBridge1 : q11EdgeS003G028082F00U = N3.frac (583463821482850189941) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (583463821482850189941 : Int) * (583463821482850189941 : Int) * (42536198730805878937137606755112025000000 : Int) = (340430030979371274820247555048059777583481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082F00U * q11EdgeS003G028082F00U) = N3.frac (340430030979371274820247555048059777583481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00U ^ 2) = (q11EdgeS003G028082F00U * q11EdgeS003G028082F00U) := pow_two q11EdgeS003G028082F00U
  have hBridge8 : (q11EdgeS003G028082F00U ^ 2) = N3.frac (340430030979371274820247555048059777583481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((340430030979371274820247555048059777583481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (346977874454622664797147555048059777583481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082F00U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (346977874454622664797147555048059777583481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082F00LogArgument = N3.frac (346977874454622664797147555048059777583481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (346977874454622664797147555048059777583481 : Int) * 42536198730805878937137606755112025000000 = (346977874454622664797147555048059777583481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082F00U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082F00AtanArgument_exact : q11EdgeS003G028082F00U / q11EdgeS003G028082Y = q11EdgeS003G028082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G028082F00U = N3.frac (583463821482850189941) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (583463821482850189941 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (583463821482850189941 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082F00U / q11EdgeS003G028082Y) = N3.frac (583463821482850189941) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082F00AtanArgument = N3.frac (583463821482850189941) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (583463821482850189941 : Int) * 80918746130000000000 = (583463821482850189941 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082F00U / q11EdgeS003G028082Y) = q11EdgeS003G028082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082F00LogK : Int := 3
def q11EdgeS003G028082F00LogDown : Rat := ((560561091093 : Rat) / 549755813888)
def q11EdgeS003G028082F00LogUp : Rat := ((1121122182187 : Rat) / 1099511627776)
def q11EdgeS003G028082F00LogY : Rat := ((10805277205 : Rat) / 1110316904981)
theorem q11EdgeS003G028082F00LogK_exact : logRed q11EdgeS003G028082F00LogArgument = q11EdgeS003G028082F00LogK := by
  have hBridge1 : q11EdgeS003G028082F00LogArgument = N3.frac (346977874454622664797147555048059777583481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18543327287677912148244068252633151494921 : Int) * 346977874454622664797147555048059777583481 + (-151262324316138676704396726747276789952321 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082F00LogArgument.num = (346977874454622664797147555048059777583481 : Int) ∧ q11EdgeS003G028082F00LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (18543327287677912148244068252633151494921) (-151262324316138676704396726747276789952321) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 346977874454622664797147555048059777583481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (346977874454622664797147555048059777583481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 346977874454622664797147555048059777583481 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (346977874454622664797147555048059777583481 : Int) * 1 * (340289589846447031497100854040896200000000 : Int) = (346977874454622664797147555048059777583481 : Int) * 42536198730805878937137606755112025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082F00LogArgument / pow2z (3 : Int)) = N3.frac (346977874454622664797147555048059777583481) (340289589846447031497100854040896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (346977874454622664797147555048059777583481 : Int) * 3 ≤ (4 : Int) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320224736021920131596960751019405467249557 rfl
  have hBridge42 : (q11EdgeS003G028082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (340289589846447031497100854040896200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340289589846447031497100854040896199999999 rfl
  have hInt45 : (2 : Int) * 340289589846447031497100854040896200000000 ≤ (346977874454622664797147555048059777583481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360354443670973931397240957062386932750443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G028082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 346977874454622664797147555048059777583481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G028082F00LogDown_exact : rdn (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK) = q11EdgeS003G028082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogArgument = N3.frac (346977874454622664797147555048059777583481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (340289589846447031497100854040896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346977874454622664797147555048059777583481 : Int) * 1 * (340289589846447031497100854040896200000000 : Int) = (346977874454622664797147555048059777583481 : Int) * 42536198730805878937137606755112025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK) = N3.frac (346977874454622664797147555048059777583481) (340289589846447031497100854040896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (340289589846447031497100854040896200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1121122182186 : Int) * 340289589846447031497100854040896200000000 ≤ (346977874454622664797147555048059777583481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31129808082937077696948130250616838368256 rfl
  have hInt18 : (346977874454622664797147555048059777583481 : Int) * 1099511627776 < ((1121122182186 : Int)+1) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309159781763509953800152723790279361631743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK)) = N3.frac (1121122182186) 1099511627776 := root129_rdn_cert (1121122182186 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F00LogDown = N3.frac (560561091093) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121122182186 : Int) * 549755813888 = (560561091093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK)) = q11EdgeS003G028082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F00LogUp_exact : rup (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK) = q11EdgeS003G028082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogArgument = N3.frac (346977874454622664797147555048059777583481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (340289589846447031497100854040896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346977874454622664797147555048059777583481 : Int) * 1 * (340289589846447031497100854040896200000000 : Int) = (346977874454622664797147555048059777583481 : Int) * 42536198730805878937137606755112025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK) = N3.frac (346977874454622664797147555048059777583481) (340289589846447031497100854040896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (340289589846447031497100854040896200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1121122182187 : Int)-1) * 340289589846447031497100854040896200000000 < (346977874454622664797147555048059777583481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31129808082937077696948130250616838368255 rfl
  have hInt18 : (346977874454622664797147555048059777583481 : Int) * 1099511627776 ≤ (1121122182187 : Int) * 340289589846447031497100854040896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309159781763509953800152723790279361631744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK)) = N3.frac (1121122182187) 1099511627776 := root129_rup_cert (1121122182187 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F00LogUp = N3.frac (1121122182187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121122182187 : Int) * 1099511627776 = (1121122182187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082F00LogArgument / pow2z q11EdgeS003G028082F00LogK)) = q11EdgeS003G028082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F00LogY_exact : logCoordinate q11EdgeS003G028082F00LogDown = q11EdgeS003G028082F00LogY := by
  have hBridge1 : q11EdgeS003G028082F00LogDown = N3.frac (560561091093) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((560561091093 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (10805277205 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082F00LogDown - (1 : Rat)) = N3.frac (10805277205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((560561091093 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1110316904981 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082F00LogDown + (1 : Rat)) = N3.frac (1110316904981) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10805277205 : Int) * 549755813888 * (1110316904981 : Int) = (10805277205 : Int) * 549755813888 * (1110316904981 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082F00LogDown - (1 : Rat)) / (q11EdgeS003G028082F00LogDown + (1 : Rat))) = N3.frac (10805277205) (1110316904981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082F00LogDown = ((q11EdgeS003G028082F00LogDown - (1 : Rat)) / (q11EdgeS003G028082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082F00LogDown = N3.frac (10805277205) (1110316904981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt23 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10805277205 : Int) * 1110316904981 = (10805277205 : Int) * 1110316904981 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082F00LogDown = q11EdgeS003G028082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082F00LogH0 : Rat := ((1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868 : Rat) / 1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093)
def q11EdgeS003G028082F00LogH1 : Rat := ((533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711 : Rat) / 1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413)
def q11EdgeS003G028082F00LogH2 : Rat := ((1298507096776515820226031796324407303212642113575002795660147439470590285408 : Rat) / 6492096279333709527892548547920811909814151527747517499712246560224148927665)
def q11EdgeS003G028082F00LogH3 : Rat := ((150471757935040262442216458417932243931732011030079 : Rat) / 1053224718690584311785970582157473674441986373372453)
def q11EdgeS003G028082F00LogH4 : Rat := ((13561890710491748842222196 : Rat) / 122047559319172111278425739)
def q11EdgeS003G028082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F00LogP1 : Rat := ((116754015476892612025 : Rat) / 1232803629486586982610361)
def q11EdgeS003G028082F00LogP2 : Rat := ((13631500129978479582938624154027174600625 : Rat) / 1519804788875302037209192759245993758213544550321)
def q11EdgeS003G028082F00LogP3 : Rat := ((1591532377148771057708174003904384151802765477497792447515625 : Rat) / 1873620859836568406318195829125775442947807078715012265429219786500475881)
def q11EdgeS003G028082F00LogP4 : Rat := ((185817795793603305764060865003635636740506664103494363066544595451419128250390625 : Rat) / 2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041)
def q11EdgeS003G028082F00LogP5 : Rat := ((21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625 : Rat) / 2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801)
def q11EdgeS003G028082F00LogP6 : Rat := ((2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625 : Rat) / 3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161)
theorem q11EdgeS003G028082F00LogH6_exact : hsum (q11EdgeS003G028082F00LogY ^ 2) 6 0 = q11EdgeS003G028082F00LogH6 := by
  have hBridge1 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt2 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge6 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge8 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082F00LogH5_exact : hsum (q11EdgeS003G028082F00LogY ^ 2) 5 1 = q11EdgeS003G028082F00LogH5 := by
  have hBridge1 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt2 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge6 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge8 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116754015476892612025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1232803629486586982610361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH6)) = q11EdgeS003G028082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 5 0 q11EdgeS003G028082F00LogH6 q11EdgeS003G028082F00LogH5 q11EdgeS003G028082F00LogH6_exact hBridge32
theorem q11EdgeS003G028082F00LogH4_exact : hsum (q11EdgeS003G028082F00LogY ^ 2) 4 2 = q11EdgeS003G028082F00LogH4 := by
  have hBridge1 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt2 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge6 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge8 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogH4 = N3.frac (13561890710491748842222196) (122047559319172111278425739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13560839924352456808713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116754015476892612025 : Int) * (1 : Int) * (13560839924352456808713971 : Int) = (116754015476892612025 : Int) * 1232803629486586982610361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH5) = N3.frac (116754015476892612025) (13560839924352456808713971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13560839924352456808713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122047559319172111278425739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13560839924352456808713971 + (116754015476892612025 : Int) * 9) * (122047559319172111278425739 : Int) = (13561890710491748842222196 : Int) * 9 * 13560839924352456808713971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH5)) = N3.frac (13561890710491748842222196) (122047559319172111278425739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122047559319172111278425739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122047559319172111278425739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13561890710491748842222196 : Int) * 122047559319172111278425739 = (13561890710491748842222196 : Int) * 122047559319172111278425739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH5)) = q11EdgeS003G028082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 4 1 q11EdgeS003G028082F00LogH5 q11EdgeS003G028082F00LogH4 q11EdgeS003G028082F00LogH5_exact hBridge32
theorem q11EdgeS003G028082F00LogH3_exact : hsum (q11EdgeS003G028082F00LogY ^ 2) 3 3 = q11EdgeS003G028082F00LogH3 := by
  have hBridge1 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt2 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge6 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge8 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogH3 = N3.frac (150471757935040262442216458417932243931732011030079) (1053224718690584311785970582157473674441986373372453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F00LogH4 = N3.frac (13561890710491748842222196) (122047559319172111278425739) := rfl
  have hInt19 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122047559319172111278425739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150460674098654901683710083165353382063140910481779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116754015476892612025 : Int) * (13561890710491748842222196 : Int) * (150460674098654901683710083165353382063140910481779 : Int) = (1583405197908679786625036082694552655871506900 : Int) * 1232803629486586982610361 * 122047559319172111278425739 := rfl
  have hBridge23 : ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH4) = N3.frac (1583405197908679786625036082694552655871506900) (150460674098654901683710083165353382063140910481779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150460674098654901683710083165353382063140910481779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1053224718690584311785970582157473674441986373372453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150460674098654901683710083165353382063140910481779 + (1583405197908679786625036082694552655871506900 : Int) * 7) * (1053224718690584311785970582157473674441986373372453 : Int) = (150471757935040262442216458417932243931732011030079 : Int) * 7 * 150460674098654901683710083165353382063140910481779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH4)) = N3.frac (150471757935040262442216458417932243931732011030079) (1053224718690584311785970582157473674441986373372453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1053224718690584311785970582157473674441986373372453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1053224718690584311785970582157473674441986373372453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150471757935040262442216458417932243931732011030079 : Int) * 1053224718690584311785970582157473674441986373372453 = (150471757935040262442216458417932243931732011030079 : Int) * 1053224718690584311785970582157473674441986373372453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH4)) = q11EdgeS003G028082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 3 2 q11EdgeS003G028082F00LogH4 q11EdgeS003G028082F00LogH3 q11EdgeS003G028082F00LogH4_exact hBridge32
theorem q11EdgeS003G028082F00LogH2_exact : hsum (q11EdgeS003G028082F00LogY ^ 2) 2 4 = q11EdgeS003G028082F00LogH2 := by
  have hBridge1 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt2 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge6 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge8 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogH2 = N3.frac (1298507096776515820226031796324407303212642113575002795660147439470590285408) (6492096279333709527892548547920811909814151527747517499712246560224148927665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F00LogH3 = N3.frac (150471757935040262442216458417932243931732011030079) (1053224718690584311785970582157473674441986373372453) := rfl
  have hInt19 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1053224718690584311785970582157473674441986373372453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1298419255866741905578509709584162381962830305549503499942449312044829785533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116754015476892612025 : Int) * (150471757935040262442216458417932243931732011030079 : Int) * (1298419255866741905578509709584162381962830305549503499942449312044829785533 : Int) = (17568181954782929504417348048984249962361605099859143539625485152099975 : Int) * 1232803629486586982610361 * 1053224718690584311785970582157473674441986373372453 := rfl
  have hBridge23 : ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH3) = N3.frac (17568181954782929504417348048984249962361605099859143539625485152099975) (1298419255866741905578509709584162381962830305549503499942449312044829785533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1298419255866741905578509709584162381962830305549503499942449312044829785533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6492096279333709527892548547920811909814151527747517499712246560224148927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1298419255866741905578509709584162381962830305549503499942449312044829785533 + (17568181954782929504417348048984249962361605099859143539625485152099975 : Int) * 5) * (6492096279333709527892548547920811909814151527747517499712246560224148927665 : Int) = (1298507096776515820226031796324407303212642113575002795660147439470590285408 : Int) * 5 * 1298419255866741905578509709584162381962830305549503499942449312044829785533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH3)) = N3.frac (1298507096776515820226031796324407303212642113575002795660147439470590285408) (6492096279333709527892548547920811909814151527747517499712246560224148927665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6492096279333709527892548547920811909814151527747517499712246560224148927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6492096279333709527892548547920811909814151527747517499712246560224148927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1298507096776515820226031796324407303212642113575002795660147439470590285408 : Int) * 6492096279333709527892548547920811909814151527747517499712246560224148927665 = (1298507096776515820226031796324407303212642113575002795660147439470590285408 : Int) * 6492096279333709527892548547920811909814151527747517499712246560224148927665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH3)) = q11EdgeS003G028082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 2 3 q11EdgeS003G028082F00LogH3 q11EdgeS003G028082F00LogH2 q11EdgeS003G028082F00LogH3_exact hBridge32
theorem q11EdgeS003G028082F00LogH1_exact : hsum (q11EdgeS003G028082F00LogY ^ 2) 1 5 = q11EdgeS003G028082F00LogH1 := by
  have hBridge1 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt2 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge6 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge8 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogH1 = N3.frac (533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711) (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F00LogH2 = N3.frac (1298507096776515820226031796324407303212642113575002795660147439470590285408) (6492096279333709527892548547920811909814151527747517499712246560224148927665) := rfl
  have hInt19 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6492096279333709527892548547920811909814151527747517499712246560224148927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116754015476892612025 : Int) * (1298507096776515820226031796324407303212642113575002795660147439470590285408 : Int) * (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) = (30321183534780044167431901384972884879049551721406130314769316603841187369425059499362272566240 : Int) * 1232803629486586982610361 * 6492096279333709527892548547920811909814151527747517499712246560224148927665 := rfl
  have hBridge23 : ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH2) = N3.frac (30321183534780044167431901384972884879049551721406130314769316603841187369425059499362272566240) (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 + (30321183534780044167431901384972884879049551721406130314769316603841187369425059499362272566240 : Int) * 3) * (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) = (533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711 : Int) * 3 * 1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH2)) = N3.frac (533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711) (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711 : Int) * 1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 = (533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711 : Int) * 1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH2)) = q11EdgeS003G028082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 1 4 q11EdgeS003G028082F00LogH2 q11EdgeS003G028082F00LogH1 q11EdgeS003G028082F00LogH2_exact hBridge32
theorem q11EdgeS003G028082F00LogH0_exact : hsum (q11EdgeS003G028082F00LogY ^ 2) 0 6 = q11EdgeS003G028082F00LogH0 := by
  have hBridge1 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt2 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge6 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge8 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F00LogH0 = N3.frac (1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868) (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F00LogH1 = N3.frac (533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711) (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413) := rfl
  have hInt19 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116754015476892612025 : Int) * (533595644926132403203817541176567614646252435245498247480294312916055061339575217676900723650468711 : Int) * (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) = (62299434186108157369632281204651118592129097991114401290530825778053215974756877819228753304492817249409381704324849775 : Int) * 1232803629486586982610361 * 1600695971227792869478950327825547925284120157081330524049938630798353660456617377852204084133707413 := rfl
  have hBridge23 : ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH1) = N3.frac (62299434186108157369632281204651118592129097991114401290530825778053215974756877819228753304492817249409381704324849775) (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 + (62299434186108157369632281204651118592129097991114401290530825778053215974756877819228753304492817249409381704324849775 : Int) * 1) * (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) = (1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868 : Int) * 1 * 1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH1)) = N3.frac (1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868) (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868 : Int) * 1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 = (1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868 : Int) * 1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F00LogY ^ 2) * q11EdgeS003G028082F00LogH1)) = q11EdgeS003G028082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 0 5 q11EdgeS003G028082F00LogH1 q11EdgeS003G028082F00LogH0 q11EdgeS003G028082F00LogH1_exact hBridge32
theorem q11EdgeS003G028082F00LogP0_exact : (q11EdgeS003G028082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F00LogP0 := by
  have hBridge1 : q11EdgeS003G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082F00LogP1_exact : (q11EdgeS003G028082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F00LogP1 := by
  have hBridge1 : q11EdgeS003G028082F00LogP1 = N3.frac (116754015476892612025) (1232803629486586982610361) := rfl
  have hBridge2 : q11EdgeS003G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt4 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge8 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge10 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116754015476892612025 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1 * 1232803629486586982610361 := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogP0 * (q11EdgeS003G028082F00LogY ^ 2)) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116754015476892612025 : Int) * 1232803629486586982610361 = (116754015476892612025 : Int) * 1232803629486586982610361 := rfl
  have hBridge19 : (q11EdgeS003G028082F00LogP0 * (q11EdgeS003G028082F00LogY ^ 2)) = q11EdgeS003G028082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 0 q11EdgeS003G028082F00LogP0 q11EdgeS003G028082F00LogP1 q11EdgeS003G028082F00LogP0_exact hBridge19
theorem q11EdgeS003G028082F00LogP2_exact : (q11EdgeS003G028082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F00LogP2 := by
  have hBridge1 : q11EdgeS003G028082F00LogP2 = N3.frac (13631500129978479582938624154027174600625) (1519804788875302037209192759245993758213544550321) := rfl
  have hBridge2 : q11EdgeS003G028082F00LogP1 = N3.frac (116754015476892612025) (1232803629486586982610361) := rfl
  have hBridge3 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt4 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge8 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge10 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge9.trans hBridge8
  have hInt11 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1519804788875302037209192759245993758213544550321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116754015476892612025 : Int) * (116754015476892612025 : Int) * (1519804788875302037209192759245993758213544550321 : Int) = (13631500129978479582938624154027174600625 : Int) * 1232803629486586982610361 * 1232803629486586982610361 := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogP1 * (q11EdgeS003G028082F00LogY ^ 2)) = N3.frac (13631500129978479582938624154027174600625) (1519804788875302037209192759245993758213544550321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1519804788875302037209192759245993758213544550321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1519804788875302037209192759245993758213544550321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13631500129978479582938624154027174600625 : Int) * 1519804788875302037209192759245993758213544550321 = (13631500129978479582938624154027174600625 : Int) * 1519804788875302037209192759245993758213544550321 := rfl
  have hBridge19 : (q11EdgeS003G028082F00LogP1 * (q11EdgeS003G028082F00LogY ^ 2)) = q11EdgeS003G028082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 1 q11EdgeS003G028082F00LogP1 q11EdgeS003G028082F00LogP2 q11EdgeS003G028082F00LogP1_exact hBridge19
theorem q11EdgeS003G028082F00LogP3_exact : (q11EdgeS003G028082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F00LogP3 := by
  have hBridge1 : q11EdgeS003G028082F00LogP3 = N3.frac (1591532377148771057708174003904384151802765477497792447515625) (1873620859836568406318195829125775442947807078715012265429219786500475881) := rfl
  have hBridge2 : q11EdgeS003G028082F00LogP2 = N3.frac (13631500129978479582938624154027174600625) (1519804788875302037209192759245993758213544550321) := rfl
  have hBridge3 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt4 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge8 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge10 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge9.trans hBridge8
  have hInt11 : (1519804788875302037209192759245993758213544550321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1873620859836568406318195829125775442947807078715012265429219786500475881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13631500129978479582938624154027174600625 : Int) * (116754015476892612025 : Int) * (1873620859836568406318195829125775442947807078715012265429219786500475881 : Int) = (1591532377148771057708174003904384151802765477497792447515625 : Int) * 1519804788875302037209192759245993758213544550321 * 1232803629486586982610361 := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogP2 * (q11EdgeS003G028082F00LogY ^ 2)) = N3.frac (1591532377148771057708174003904384151802765477497792447515625) (1873620859836568406318195829125775442947807078715012265429219786500475881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1873620859836568406318195829125775442947807078715012265429219786500475881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1873620859836568406318195829125775442947807078715012265429219786500475881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1591532377148771057708174003904384151802765477497792447515625 : Int) * 1873620859836568406318195829125775442947807078715012265429219786500475881 = (1591532377148771057708174003904384151802765477497792447515625 : Int) * 1873620859836568406318195829125775442947807078715012265429219786500475881 := rfl
  have hBridge19 : (q11EdgeS003G028082F00LogP2 * (q11EdgeS003G028082F00LogY ^ 2)) = q11EdgeS003G028082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 2 q11EdgeS003G028082F00LogP2 q11EdgeS003G028082F00LogP3 q11EdgeS003G028082F00LogP2_exact hBridge19
theorem q11EdgeS003G028082F00LogP4_exact : (q11EdgeS003G028082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F00LogP4 := by
  have hBridge1 : q11EdgeS003G028082F00LogP4 = N3.frac (185817795793603305764060865003635636740506664103494363066544595451419128250390625) (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041) := rfl
  have hBridge2 : q11EdgeS003G028082F00LogP3 = N3.frac (1591532377148771057708174003904384151802765477497792447515625) (1873620859836568406318195829125775442947807078715012265429219786500475881) := rfl
  have hBridge3 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt4 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge8 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge10 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge9.trans hBridge8
  have hInt11 : (1873620859836568406318195829125775442947807078715012265429219786500475881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1591532377148771057708174003904384151802765477497792447515625 : Int) * (116754015476892612025 : Int) * (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 : Int) = (185817795793603305764060865003635636740506664103494363066544595451419128250390625 : Int) * 1873620859836568406318195829125775442947807078715012265429219786500475881 * 1232803629486586982610361 := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogP3 * (q11EdgeS003G028082F00LogY ^ 2)) = N3.frac (185817795793603305764060865003635636740506664103494363066544595451419128250390625) (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185817795793603305764060865003635636740506664103494363066544595451419128250390625 : Int) * 2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 = (185817795793603305764060865003635636740506664103494363066544595451419128250390625 : Int) * 2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 := rfl
  have hBridge19 : (q11EdgeS003G028082F00LogP3 * (q11EdgeS003G028082F00LogY ^ 2)) = q11EdgeS003G028082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 3 q11EdgeS003G028082F00LogP3 q11EdgeS003G028082F00LogP4 q11EdgeS003G028082F00LogP3_exact hBridge19
theorem q11EdgeS003G028082F00LogP5_exact : (q11EdgeS003G028082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F00LogP5 := by
  have hBridge1 : q11EdgeS003G028082F00LogP5 = N3.frac (21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625) (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801) := rfl
  have hBridge2 : q11EdgeS003G028082F00LogP4 = N3.frac (185817795793603305764060865003635636740506664103494363066544595451419128250390625) (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041) := rfl
  have hBridge3 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt4 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge8 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge10 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge9.trans hBridge8
  have hInt11 : (2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185817795793603305764060865003635636740506664103494363066544595451419128250390625 : Int) * (116754015476892612025 : Int) * (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 : Int) = (21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625 : Int) * 2309806596288301398959524282576548232733218119886479832683894128136152468191367067607798101203041 * 1232803629486586982610361 := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogP4 * (q11EdgeS003G028082F00LogY ^ 2)) = N3.frac (21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625) (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625 : Int) * 2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 = (21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625 : Int) * 2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 := rfl
  have hBridge19 : (q11EdgeS003G028082F00LogP4 * (q11EdgeS003G028082F00LogY ^ 2)) = q11EdgeS003G028082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 4 q11EdgeS003G028082F00LogP4 q11EdgeS003G028082F00LogP5 q11EdgeS003G028082F00LogP4_exact hBridge19
theorem q11EdgeS003G028082F00LogP6_exact : (q11EdgeS003G028082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F00LogP6 := by
  have hBridge1 : q11EdgeS003G028082F00LogP6 = N3.frac (2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625) (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161) := rfl
  have hBridge2 : q11EdgeS003G028082F00LogP5 = N3.frac (21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625) (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801) := rfl
  have hBridge3 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hInt4 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge8 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge10 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge9.trans hBridge8
  have hInt11 : (2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21694973805968431261966286966045174469200376094893622584121525428172061687007232851486628382822265625 : Int) * (116754015476892612025 : Int) * (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 : Int) = (2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625 : Int) * 2847537955316277716984511203217206922592019876225404177750573640279592489857690405950380304381637643117670546260651307801 * 1232803629486586982610361 := rfl
  have hBridge15 : (q11EdgeS003G028082F00LogP5 * (q11EdgeS003G028082F00LogY ^ 2)) = N3.frac (2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625) (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625 : Int) * 3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 = (2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625 : Int) * 3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 := rfl
  have hBridge19 : (q11EdgeS003G028082F00LogP5 * (q11EdgeS003G028082F00LogY ^ 2)) = q11EdgeS003G028082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00LogY ^ 2) 5 q11EdgeS003G028082F00LogP5 q11EdgeS003G028082F00LogP6 q11EdgeS003G028082F00LogP5_exact hBridge19
def q11EdgeS003G028082F00LogPositive : QI := ⟨((2307771076831 : Rat) / 1099511627776), ((2307771076833 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082F00LogPositive_exact : logPos q11EdgeS003G028082F00LogArgument q11EdgeS003G028082F00LogK = q11EdgeS003G028082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082F00LogArgument q11EdgeS003G028082F00LogK q11EdgeS003G028082F00LogDown q11EdgeS003G028082F00LogUp q11EdgeS003G028082F00LogY q11EdgeS003G028082F00LogH0 q11EdgeS003G028082F00LogP6 q11EdgeS003G028082F00LogPositive
    q11EdgeS003G028082F00LogDown_exact q11EdgeS003G028082F00LogUp_exact q11EdgeS003G028082F00LogY_exact q11EdgeS003G028082F00LogH0_exact q11EdgeS003G028082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F00LogDown = N3.frac (560561091093) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082F00LogUp = N3.frac (1121122182187) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082F00LogY = N3.frac (10805277205) (1110316904981) := rfl
  have hBridge7 : q11EdgeS003G028082F00LogH0 = N3.frac (1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868) (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093) := rfl
  have hBridge8 : q11EdgeS003G028082F00LogP6 = N3.frac (2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625) (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (560561091093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560561091092 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1110316904981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110316904980 rfl
  have hInt15 : (0 : Int) * 1110316904981 ≤ (10805277205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10805277205 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G028082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10805277205 : Int) * (1973406102468366566027635896110729048474861903322196209582438063539535648687354208201432779689779379497795097940335681155868 : Int) * (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 : Int) = (21323199975209335489482541548285008743416765339490240473938520576288086161046356597639765662721760100766569719535451585641648552388940 : Int) * 1110316904981 * 1973343803034180457870266263829524397356269774224205095181147532713757595471379451323613550936474886680545688558631356306093 := rfl
  have hBridge21 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0) = N3.frac (21323199975209335489482541548285008743416765339490240473938520576288086161046356597639765662721760100766569719535451585641648552388940) (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21323199975209335489482541548285008743416765339490240473938520576288086161046356597639765662721760100766569719535451585641648552388940 : Int) * (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 : Int) = (42646399950418670978965083096570017486833530678980480947877041152576172322092713195279531325443520201533139439070903171283297104777880 : Int) * 1 * 2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) = N3.frac (42646399950418670978965083096570017486833530678980480947877041152576172322092713195279531325443520201533139439070903171283297104777880) (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3897717671035479134382161225318795554462598200320758123987709508924508329872748910693335119056262896306914470651101380377540931044633494878110632194259907941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10805277205 : Int) * (2532975307512818039228321517138712419382633485352661703597052280319926864254198788497269862120303656959846270234619140625 : Int) * (3897717671035479134382161225318795554462598200320758123987709508924508329872748910693335119056262896306914470651101380377540931044633494878110632194259907941 : Int) = (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125 : Int) * 1110316904981 * 3510455126414721913816164891843471200150396839291225295659389054823079291866124849498523568995587655326053633401444427626875027332439039462726161 := rfl
  have hBridge31 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) = N3.frac (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125) (3897717671035479134382161225318795554462598200320758123987709508924508329872748910693335119056262896306914470651101380377540931044633494878110632194259907941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1110316904981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10805277205 : Int) * (10805277205 : Int) * (1232803629486586982610361 : Int) = (116754015476892612025 : Int) * 1110316904981 * 1110316904981 := rfl
  have hBridge36 : (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) = N3.frac (116754015476892612025) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G028082F00LogY ^ 2) = (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogY) := pow_two q11EdgeS003G028082F00LogY
  have hBridge38 : (q11EdgeS003G028082F00LogY ^ 2) = N3.frac (116754015476892612025) (1232803629486586982610361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1232803629486586982610361 - (116754015476892612025 : Int) * 1) * (1232803629486586982610361 : Int) = (1232686875471110089998336 : Int) * 1 * 1232803629486586982610361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2)) = N3.frac (1232686875471110089998336) (1232803629486586982610361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3897717671035479134382161225318795554462598200320758123987709508924508329872748910693335119056262896306914470651101380377540931044633494878110632194259907941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1232803629486586982610361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3897348533422315102562048474595162551604875531415514467143389623688185204284969860789929614366131946817898474773109639104652075692090657792178719135331516416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1232686875471110089998336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125 : Int) * 1232803629486586982610361 * (3897348533422315102562048474595162551604875531415514467143389623688185204284969860789929614366131946817898474773109639104652075692090657792178719135331516416 : Int) = (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125 : Int) * 3897717671035479134382161225318795554462598200320758123987709508924508329872748910693335119056262896306914470651101380377540931044633494878110632194259907941 * (1232686875471110089998336 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))) = N3.frac (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125) (3897348533422315102562048474595162551604875531415514467143389623688185204284969860789929614366131946817898474773109639104652075692090657792178719135331516416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3897348533422315102562048474595162551604875531415514467143389623688185204284969860789929614366131946817898474773109639104652075692090657792178719135331516416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125 : Int) * (1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 : Int) = (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125 : Int) * 1 * 3897348533422315102562048474595162551604875531415514467143389623688185204284969860789929614366131946817898474773109639104652075692090657792178719135331516416 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2)))) = N3.frac (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125) (1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G028082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G028082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G028082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G028082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1121122182187 : Int) * 549755813888 - (560561091093 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G028082F00LogUp - q11EdgeS003G028082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1121122182186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (560561091093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1121122182186 : Int) = (1 : Int) * 1099511627776 * (560561091093 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G028082F00LogUp - q11EdgeS003G028082F00LogDown) / q11EdgeS003G028082F00LogDown) = N3.frac (1) (1121122182186) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((42646399950418670978965083096570017486833530678980480947877041152576172322092713195279531325443520201533139439070903171283297104777880 : Int) * 1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 - (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125 : Int) * 2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233) * (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 : Int) = (2920536528054049766081132949742325732849678108452367096305801030124646139120908039954285226693678507190403494501372508608818261523286853133441723686230143135 : Int) * 2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 * 1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) = N3.frac (2920536528054049766081132949742325732849678108452367096305801030124646139120908039954285226693678507190403494501372508608818261523286853133441723686230143135) (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G028082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2920536528054049766081132949742325732849678108452367096305801030124646139120908039954285226693678507190403494501372508608818261523286853133441723686230143135 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016) * (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 : Int) = (150173383510581440540327250087876093941831444758764258010701392811238864482683960520891976755827712418190167744157446903312667170502265892293438948486000143497415043095370283 : Int) * 150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) + ((q11EdgeS003G028082F00LogK : Rat) * L2.lo)) = N3.frac (150173383510581440540327250087876093941831444758764258010701392811238864482683960520891976755827712418190167744157446903312667170502265892293438948486000143497415043095370283) (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16671990948528792383182096252434862026309745328833034109446722279110570040552371071156921128121786661387676808751635678392122768238387813888764520745584820224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((42646399950418670978965083096570017486833530678980480947877041152576172322092713195279531325443520201533139439070903171283297104777880 : Int) * 1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 + (27369500351096118004586578279549946128205569772150816891953695509734175853593023494888166245902010072226366504070400202052001953125 : Int) * 2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233) * (16671990948528792383182096252434862026309745328833034109446722279110570040552371071156921128121786661387676808751635678392122768238387813888764520745584820224 : Int) = (324504058672672196231237462738375533516872312753935794110833863753599005594078822313710413972973328946224634142108264168707709375969831108341426632725658265 : Int) * 2191036983848347322936347500881575917481842674511899051656502246062683781202462654160276541716697990321576189784583110487119416632349233 * 1948674266711157551281024237297581275802437765707757233571694811844092602142484930394964807183065973408949237386554819552326037846045328896089359567665758208 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) = N3.frac (324504058672672196231237462738375533516872312753935794110833863753599005594078822313710413972973328946224634142108264168707709375969831108341426632725658265) (16671990948528792383182096252434862026309745328833034109446722279110570040552371071156921128121786661387676808751635678392122768238387813888764520745584820224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16671990948528792383182096252434862026309745328833034109446722279110570040552371071156921128121786661387676808751635678392122768238387813888764520745584820224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1121122182186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((324504058672672196231237462738375533516872312753935794110833863753599005594078822313710413972973328946224634142108264168707709375969831108341426632725658265 : Int) * 1121122182186 + (1 : Int) * 16671990948528792383182096252434862026309745328833034109446722279110570040552371071156921128121786661387676808751635678392122768238387813888764520745584820224) * (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 : Int) = (2920536528187887023893832374965888433914644766565343341107311411147270577779097263667897855950960793781645850433322384747483322083797920311891163767571763041 : Int) * 16671990948528792383182096252434862026309745328833034109446722279110570040552371071156921128121786661387676808751635678392122768238387813888764520745584820224 * 1121122182186 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) + ((q11EdgeS003G028082F00LogUp - q11EdgeS003G028082F00LogDown) / q11EdgeS003G028082F00LogDown)) = N3.frac (2920536528187887023893832374965888433914644766565343341107311411147270577779097263667897855950960793781645850433322384747483322083797920311891163767571763041) (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G028082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2920536528187887023893832374965888433914644766565343341107311411147270577779097263667897855950960793781645850433322384747483322083797920311891163767571763041 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016) * (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 : Int) = (150173383510645259118219001940309222344260492942648267142853889866722261184312288236407875470061204461452877946561105825506257494139658523106578270206017619999355122813068757 : Int) * 150047918536759131448638866271913758236787707959497306985020500511995130364971339640412290153096079952489091278764721105529104914145490324998880686710263382016 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) + ((q11EdgeS003G028082F00LogUp - q11EdgeS003G028082F00LogDown) / q11EdgeS003G028082F00LogDown)) + ((q11EdgeS003G028082F00LogK : Rat) * L2.hi)) = N3.frac (150173383510645259118219001940309222344260492942648267142853889866722261184312288236407875470061204461452877946561105825506257494139658523106578270206017619999355122813068757) (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2307771076831 : Int) * 71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 ≤ (150173383510581440540327250087876093941831444758764258010701392811238864482683960520891976755827712418190167744157446903312667170502265892293438948486000143497415043095370283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6889992977600406964231501242692317049992316795700205724164192025709326944840891799858801570236265177617998544620055921742703535128192031246472270258347682059769470787780608 rfl
  have hInt114 : (150173383510581440540327250087876093941831444758764258010701392811238864482683960520891976755827712418190167744157446903312667170502265892293438948486000143497415043095370283 : Int) * 1099511627776 < ((2307771076831 : Int)+1) * 71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64658430091761819259065077294253864360219107058887972426499422491500265094730555401112940179096200925215316007098046106879496912977377009528293071839060317940230529212219391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) + ((q11EdgeS003G028082F00LogK : Rat) * L2.lo))) = N3.frac (2307771076831) 1099511627776 := root129_rdn_cert (2307771076831 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2307771076833 : Int)-1) * 71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 < (150173383510645259118219001940309222344260492942648267142853889866722261184312288236407875470061204461452877946561105825506257494139658523106578270206017619999355122813068757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5510838368347706333947278648527296648424343810953163711097071457411731144930691493299356445430507720994133352282183229352723772804453103520674639976907154481621174878994431 rfl
  have hInt118 : (150173383510645259118219001940309222344260492942648267142853889866722261184312288236407875470061204461452877946561105825506257494139658523106578270206017619999355122813068757 : Int) * 1099511627776 ≤ (2307771076833 : Int) * 71548423069362226223296578536946181410211423854588178150663614517209592039571447200971741749332466102833314551718102028622200448105569040774765342097408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66037584701014519889349299888418884761787080043635014439566543059797860894640755707672385303901958381839181199435918799269476675301115937254090702120500845518378825121005568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) + ((q11EdgeS003G028082F00LogUp - q11EdgeS003G028082F00LogDown) / q11EdgeS003G028082F00LogDown)) + ((q11EdgeS003G028082F00LogK : Rat) * L2.hi))) = N3.frac (2307771076833) 1099511627776 := root129_rup_cert (2307771076833 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G028082F00LogPositive.lo = N3.frac (2307771076831) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G028082F00LogPositive.hi = N3.frac (2307771076833) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2307771076831 : Int) * 1099511627776 = (2307771076831 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) + ((q11EdgeS003G028082F00LogK : Rat) * L2.lo))) = q11EdgeS003G028082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2307771076833 : Int) * 1099511627776 = (2307771076833 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F00LogY * q11EdgeS003G028082F00LogP6) / ((1 : Rat) - (q11EdgeS003G028082F00LogY ^ 2))))) + ((q11EdgeS003G028082F00LogUp - q11EdgeS003G028082F00LogDown) / q11EdgeS003G028082F00LogDown)) + ((q11EdgeS003G028082F00LogK : Rat) * L2.hi))) = q11EdgeS003G028082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G028082F00LogValue : QI := ⟨((2307771076831 : Rat) / 1099511627776), ((2307771076833 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082F00LogValue_exact : logI q11EdgeS003G028082F00LogArgument = q11EdgeS003G028082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082F00LogArgument q11EdgeS003G028082F00LogK q11EdgeS003G028082F00LogPositive q11EdgeS003G028082F00LogValue q11EdgeS003G028082F00LogK_exact q11EdgeS003G028082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F00LogArgument = N3.frac (346977874454622664797147555048059777583481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (346977874454622664797147555048059777583481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346977874454622664797147555048059777583480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F00LogPositive.lo = N3.frac (2307771076831) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082F00LogPositive.hi = N3.frac (2307771076833) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G028082F00LogValue.lo = N3.frac (2307771076831) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082F00LogValue.hi = N3.frac (2307771076833) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2307771076831 : Int) * 1099511627776 = (2307771076831 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082F00LogPositive.lo = q11EdgeS003G028082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2307771076833 : Int) * 1099511627776 = (2307771076833 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G028082F00LogPositive.hi = q11EdgeS003G028082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082F00AtanMagnitude : Rat := ((583463821482850189941 : Rat) / 80918746130000000000)
def q11EdgeS003G028082F00AtanReduced : Rat := ((80918746130000000000 : Rat) / 583463821482850189941)
def q11EdgeS003G028082F00AtanRatio : Rat := ((-259788836962850189941 : Rat) / 2414774032061400759764)
def q11EdgeS003G028082F00AtanDown : Rat := ((-118288851551 : Rat) / 1099511627776)
def q11EdgeS003G028082F00AtanUp : Rat := ((-59144425775 : Rat) / 549755813888)
def q11EdgeS003G028082F00AtanIndex : Nat := 1
theorem q11EdgeS003G028082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082F00AtanArgument = q11EdgeS003G028082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082F00AtanArgument = N3.frac (583463821482850189941) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (583463821482850189941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583463821482850189941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082F00AtanMagnitude = N3.frac (583463821482850189941) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (583463821482850189941 : Int) * 80918746130000000000 = (583463821482850189941 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082F00AtanArgument = q11EdgeS003G028082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082F00AtanMagnitude = q11EdgeS003G028082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G028082F00AtanMagnitude = N3.frac (583463821482850189941) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (583463821482850189941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502545075352850189940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (583463821482850189941 : Int) = (80918746130000000000 : Int) * 1 * (583463821482850189941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082F00AtanMagnitude) = N3.frac (80918746130000000000) (583463821482850189941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082F00AtanReduced = N3.frac (80918746130000000000) (583463821482850189941) := rfl
  have hInt14 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 583463821482850189941 = (80918746130000000000 : Int) * 583463821482850189941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082F00AtanMagnitude) = q11EdgeS003G028082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082F00AtanIndex_exact : atIdx q11EdgeS003G028082F00AtanReduced = q11EdgeS003G028082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G028082F00AtanReduced = N3.frac (80918746130000000000) (583463821482850189941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (583463821482850189941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583463821482850189940 rfl
  have hInt12 : (1 : Int) * 583463821482850189941 ≤ (80918746130000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63886147557149810059 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (583463821482850189941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583463821482850189940 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (80918746130000000000 : Int) * 8 < (3 : Int) * 583463821482850189941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103041495408550569822 rfl
  have hBridge25 : q11EdgeS003G028082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082F00AtanIndex]
theorem q11EdgeS003G028082F00AtanRatio_exact : (q11EdgeS003G028082F00AtanReduced - (q11EdgeS003G028082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082F00AtanReduced * ((q11EdgeS003G028082F00AtanIndex : Rat) / 4)) = q11EdgeS003G028082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G028082F00AtanReduced = N3.frac (80918746130000000000) (583463821482850189941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2333855285931400759764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 4 - (1 : Int) * 583463821482850189941) * (2333855285931400759764 : Int) = (-259788836962850189941 : Int) * 583463821482850189941 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082F00AtanReduced - ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-259788836962850189941) (2333855285931400759764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (1 : Int) * (583463821482850189941 : Int) = (20229686532500000000 : Int) * 583463821482850189941 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082F00AtanReduced * ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (20229686532500000000) (583463821482850189941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 583463821482850189941 + (20229686532500000000 : Int) * 1) * (583463821482850189941 : Int) = (603693508015350189941 : Int) * 1 * 583463821482850189941 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082F00AtanReduced * ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (603693508015350189941) (583463821482850189941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2333855285931400759764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (583463821482850189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2414774032061400759764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (603693508015350189941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-259788836962850189941 : Int) * 583463821482850189941 * (2414774032061400759764 : Int) = (-259788836962850189941 : Int) * 2333855285931400759764 * (603693508015350189941 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F00AtanReduced - ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F00AtanReduced * ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-259788836962850189941) (2414774032061400759764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082F00AtanRatio = N3.frac (-259788836962850189941) (2414774032061400759764) := rfl
  have hInt35 : (2414774032061400759764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2414774032061400759764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-259788836962850189941 : Int) * 2414774032061400759764 = (-259788836962850189941 : Int) * 2414774032061400759764 := rfl
  have hBridge38 : ((q11EdgeS003G028082F00AtanReduced - ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F00AtanReduced * ((q11EdgeS003G028082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082F00AtanDown_exact : rdn q11EdgeS003G028082F00AtanRatio = q11EdgeS003G028082F00AtanDown := by
  have hBridge1 : q11EdgeS003G028082F00AtanRatio = N3.frac (-259788836962850189941) (2414774032061400759764) := rfl
  have hInt2 : 0 < (2414774032061400759764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-118288851551 : Int) * 2414774032061400759764 ≤ (-259788836962850189941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663460606382718392748 rfl
  have hInt4 : (-259788836962850189941 : Int) * 1099511627776 < ((-118288851551 : Int)+1) * 2414774032061400759764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1751313425678682367015 rfl
  have hBridge5 : (rdn q11EdgeS003G028082F00AtanRatio) = N3.frac (-118288851551) 1099511627776 := root129_rdn_cert (-118288851551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118288851551 : Int) * 1099511627776 = (-118288851551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082F00AtanRatio) = q11EdgeS003G028082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082F00AtanUp_exact : rup q11EdgeS003G028082F00AtanRatio = q11EdgeS003G028082F00AtanUp := by
  have hBridge1 : q11EdgeS003G028082F00AtanRatio = N3.frac (-259788836962850189941) (2414774032061400759764) := rfl
  have hInt2 : 0 < (2414774032061400759764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-118288851550 : Int)-1) * 2414774032061400759764 < (-259788836962850189941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663460606382718392747 rfl
  have hInt4 : (-259788836962850189941 : Int) * 1099511627776 ≤ (-118288851550 : Int) * 2414774032061400759764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751313425678682367016 rfl
  have hBridge5 : (rup q11EdgeS003G028082F00AtanRatio) = N3.frac (-118288851550) 1099511627776 := root129_rup_cert (-118288851550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F00AtanUp = N3.frac (-59144425775) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118288851550 : Int) * 549755813888 = (-59144425775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082F00AtanRatio) = q11EdgeS003G028082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082F00AtanH0 : Rat := ((8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G028082F00AtanH1 : Rat := ((2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G028082F00AtanH2 : Rat := ((1214392676169290283480277440117809926936156127182554633531282544603483657093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G028082F00AtanH3 : Rat := ((143398495602188808810805982304499612967058170073535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G028082F00AtanH4 : Rat := ((13172253744149630285817527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F00AtanP1 : Rat := ((13992252401254515105601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082F00AtanP2 : Rat := ((195783127260412743995937499534981088181571201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082F00AtanP3 : Rat := ((2739446932534628532737732783479247726007323961196774088284615396801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082F00AtanP4 : Rat := ((38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082F00AtanP5 : Rat := ((536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082F00AtanP6 : Rat := ((7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082F00AtanH6_exact : hsum (-q11EdgeS003G028082F00AtanDown ^ 2) 6 0 = q11EdgeS003G028082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge8 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (-13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082F00AtanH5_exact : hsum (-q11EdgeS003G028082F00AtanDown ^ 2) 5 1 = q11EdgeS003G028082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge8 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (-13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13992252401254515105601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH6)) = q11EdgeS003G028082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F00AtanDown ^ 2) 5 0 q11EdgeS003G028082F00AtanH6 q11EdgeS003G028082F00AtanH5 q11EdgeS003G028082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0074b99ae01f6727 : q11EdgeS003G028082F00AtanH4 = N3.frac (13172253744149630285817527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanH4_exact : hsum (-q11EdgeS003G028082F00AtanDown ^ 2) 4 2 = q11EdgeS003G028082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge8 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (-13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F00AtanH4 = N3.frac (13172253744149630285817527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0074b99ae01f6727
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13992252401254515105601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13992252401254515105601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH5) = N3.frac (-13992252401254515105601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13992252401254515105601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13172253744149630285817527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH5)) = N3.frac (13172253744149630285817527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13172253744149630285817527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13172253744149630285817527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH5)) = q11EdgeS003G028082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F00AtanDown ^ 2) 4 1 q11EdgeS003G028082F00AtanH5 q11EdgeS003G028082F00AtanH4 q11EdgeS003G028082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc8b1ffc044102fb : q11EdgeS003G028082F00AtanH3 = N3.frac (143398495602188808810805982304499612967058170073535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanH3_exact : hsum (-q11EdgeS003G028082F00AtanDown ^ 2) 3 3 = q11EdgeS003G028082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge8 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (-13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F00AtanH3 = N3.frac (143398495602188808810805982304499612967058170073535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc8b1ffc044102fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F00AtanH4 = N3.frac (13172253744149630285817527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0074b99ae01f6727
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13992252401254515105601 : Int) * (13172253744149630285817527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-184309499081511441622688019201772282697021668727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH4) = N3.frac (-184309499081511441622688019201772282697021668727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-184309499081511441622688019201772282697021668727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143398495602188808810805982304499612967058170073535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH4)) = N3.frac (143398495602188808810805982304499612967058170073535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143398495602188808810805982304499612967058170073535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143398495602188808810805982304499612967058170073535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH4)) = q11EdgeS003G028082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F00AtanDown ^ 2) 3 2 q11EdgeS003G028082F00AtanH4 q11EdgeS003G028082F00AtanH3 q11EdgeS003G028082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c064a201e193f549 : q11EdgeS003G028082F00AtanH2 = N3.frac (1214392676169290283480277440117809926936156127182554633531282544603483657093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanH2_exact : hsum (-q11EdgeS003G028082F00AtanDown ^ 2) 2 4 = q11EdgeS003G028082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge8 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (-13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F00AtanH2 = N3.frac (1214392676169290283480277440117809926936156127182554633531282544603483657093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c064a201e193f549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F00AtanH3 = N3.frac (143398495602188808810805982304499612967058170073535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc8b1ffc044102fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13992252401254515105601 : Int) * (143398495602188808810805982304499612967058170073535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2006467944426011384189545579406520906458042670449860889398110578460369535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH3) = N3.frac (-2006467944426011384189545579406520906458042670449860889398110578460369535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2006467944426011384189545579406520906458042670449860889398110578460369535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214392676169290283480277440117809926936156127182554633531282544603483657093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH3)) = N3.frac (1214392676169290283480277440117809926936156127182554633531282544603483657093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214392676169290283480277440117809926936156127182554633531282544603483657093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214392676169290283480277440117809926936156127182554633531282544603483657093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH3)) = q11EdgeS003G028082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F00AtanDown ^ 2) 2 3 q11EdgeS003G028082F00AtanH3 q11EdgeS003G028082F00AtanH2 q11EdgeS003G028082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_75e5c64bad57c541 : q11EdgeS003G028082F00AtanH1 = N3.frac (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanH1_exact : hsum (-q11EdgeS003G028082F00AtanDown ^ 2) 1 5 = q11EdgeS003G028082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge8 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (-13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F00AtanH1 = N3.frac (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75e5c64bad57c541
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F00AtanH2 = N3.frac (1214392676169290283480277440117809926936156127182554633531282544603483657093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c064a201e193f549
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13992252401254515105601 : Int) * (1214392676169290283480277440117809926936156127182554633531282544603483657093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16992088839195648731709190560287765711506427491715963307436654372495650026300513565950502567677893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH2) = N3.frac (-16992088839195648731709190560287765711506427491715963307436654372495650026300513565950502567677893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16992088839195648731709190560287765711506427491715963307436654372495650026300513565950502567677893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH2)) = N3.frac (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH2)) = q11EdgeS003G028082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F00AtanDown ^ 2) 1 4 q11EdgeS003G028082F00AtanH2 q11EdgeS003G028082F00AtanH1 q11EdgeS003G028082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa6becf092304343 : q11EdgeS003G028082F00AtanH0 = N3.frac (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanH0_exact : hsum (-q11EdgeS003G028082F00AtanDown ^ 2) 0 6 = q11EdgeS003G028082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge8 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (-13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F00AtanH0 = N3.frac (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa6becf092304343
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F00AtanH1 = N3.frac (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75e5c64bad57c541
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13992252401254515105601 : Int) * (2450072937649455496434540880065544926654617295830217985981396402662168133250339321710570707844067387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-34282038945074297538784855022824961088430271398125604623404047144151389497382751548231271565745670045021456317043665134587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH1) = N3.frac (-34282038945074297538784855022824961088430271398125604623404047144151389497382751548231271565745670045021456317043665134587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-34282038945074297538784855022824961088430271398125604623404047144151389497382751548231271565745670045021456317043665134587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH1)) = N3.frac (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F00AtanDown ^ 2)) * q11EdgeS003G028082F00AtanH1)) = q11EdgeS003G028082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F00AtanDown ^ 2) 0 5 q11EdgeS003G028082F00AtanH1 q11EdgeS003G028082F00AtanH0 q11EdgeS003G028082F00AtanH1_exact hBridge33
theorem q11EdgeS003G028082F00AtanP0_exact : (q11EdgeS003G028082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ccc5d4819b7c1a85 : q11EdgeS003G028082F00AtanP1 = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanP1_exact : (q11EdgeS003G028082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G028082F00AtanP1 = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccc5d4819b7c1a85
  have hBridge2 : q11EdgeS003G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge10 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13992252401254515105601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00AtanP0 * (q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13992252401254515105601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13992252401254515105601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F00AtanP0 * (q11EdgeS003G028082F00AtanDown ^ 2)) = q11EdgeS003G028082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00AtanDown ^ 2) 0 q11EdgeS003G028082F00AtanP0 q11EdgeS003G028082F00AtanP1 q11EdgeS003G028082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fdb7f7683281b88e : q11EdgeS003G028082F00AtanP2 = N3.frac (195783127260412743995937499534981088181571201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanP2_exact : (q11EdgeS003G028082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G028082F00AtanP2 = N3.frac (195783127260412743995937499534981088181571201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdb7f7683281b88e
  have hBridge2 : q11EdgeS003G028082F00AtanP1 = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccc5d4819b7c1a85
  have hBridge3 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge10 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13992252401254515105601 : Int) * (13992252401254515105601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (195783127260412743995937499534981088181571201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00AtanP1 * (q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (195783127260412743995937499534981088181571201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195783127260412743995937499534981088181571201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (195783127260412743995937499534981088181571201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F00AtanP1 * (q11EdgeS003G028082F00AtanDown ^ 2)) = q11EdgeS003G028082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00AtanDown ^ 2) 1 q11EdgeS003G028082F00AtanP1 q11EdgeS003G028082F00AtanP2 q11EdgeS003G028082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_097be17dd51ea82b : q11EdgeS003G028082F00AtanP3 = N3.frac (2739446932534628532737732783479247726007323961196774088284615396801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanP3_exact : (q11EdgeS003G028082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G028082F00AtanP3 = N3.frac (2739446932534628532737732783479247726007323961196774088284615396801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_097be17dd51ea82b
  have hBridge2 : q11EdgeS003G028082F00AtanP2 = N3.frac (195783127260412743995937499534981088181571201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdb7f7683281b88e
  have hBridge3 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge10 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195783127260412743995937499534981088181571201 : Int) * (13992252401254515105601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2739446932534628532737732783479247726007323961196774088284615396801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00AtanP2 * (q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (2739446932534628532737732783479247726007323961196774088284615396801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2739446932534628532737732783479247726007323961196774088284615396801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2739446932534628532737732783479247726007323961196774088284615396801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F00AtanP2 * (q11EdgeS003G028082F00AtanDown ^ 2)) = q11EdgeS003G028082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00AtanDown ^ 2) 2 q11EdgeS003G028082F00AtanP2 q11EdgeS003G028082F00AtanP3 q11EdgeS003G028082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_050ee64ee33f4f34 : q11EdgeS003G028082F00AtanP4 = N3.frac (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanP4_exact : (q11EdgeS003G028082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G028082F00AtanP4 = N3.frac (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_050ee64ee33f4f34
  have hBridge2 : q11EdgeS003G028082F00AtanP3 = N3.frac (2739446932534628532737732783479247726007323961196774088284615396801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_097be17dd51ea82b
  have hBridge3 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge10 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2739446932534628532737732783479247726007323961196774088284615396801 : Int) * (13992252401254515105601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00AtanP3 * (q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F00AtanP3 * (q11EdgeS003G028082F00AtanDown ^ 2)) = q11EdgeS003G028082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00AtanDown ^ 2) 3 q11EdgeS003G028082F00AtanP3 q11EdgeS003G028082F00AtanP4 q11EdgeS003G028082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64ab83fe4f8332e5 : q11EdgeS003G028082F00AtanP5 = N3.frac (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanP5_exact : (q11EdgeS003G028082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G028082F00AtanP5 = N3.frac (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64ab83fe4f8332e5
  have hBridge2 : q11EdgeS003G028082F00AtanP4 = N3.frac (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_050ee64ee33f4f34
  have hBridge3 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge10 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38331032919866971728165035146532968872924309242817186242338410340670659353861477032582401 : Int) * (13992252401254515105601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00AtanP4 * (q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F00AtanP4 * (q11EdgeS003G028082F00AtanDown ^ 2)) = q11EdgeS003G028082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00AtanDown ^ 2) 4 q11EdgeS003G028082F00AtanP4 q11EdgeS003G028082F00AtanP5 q11EdgeS003G028082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_676e30969d5f3c01 : q11EdgeS003G028082F00AtanP6 = N3.frac (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanP6_exact : (q11EdgeS003G028082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G028082F00AtanP6 = N3.frac (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_676e30969d5f3c01
  have hBridge2 : q11EdgeS003G028082F00AtanP5 = N3.frac (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64ab83fe4f8332e5
  have hBridge3 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118288851551 : Int) * (-118288851551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13992252401254515105601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F00AtanDown ^ 2) = (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanDown) := pow_two q11EdgeS003G028082F00AtanDown
  have hBridge10 : (q11EdgeS003G028082F00AtanDown ^ 2) = N3.frac (13992252401254515105601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (536337487415574502655411682033591325924109144975795642720039386450978706179355623881167807876668346908249128001 : Int) * (13992252401254515105601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F00AtanP5 * (q11EdgeS003G028082F00AtanDown ^ 2)) = N3.frac (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F00AtanP5 * (q11EdgeS003G028082F00AtanDown ^ 2)) = q11EdgeS003G028082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F00AtanDown ^ 2) 5 q11EdgeS003G028082F00AtanP5 q11EdgeS003G028082F00AtanP6 q11EdgeS003G028082F00AtanP5_exact hBridge19
def q11EdgeS003G028082F00AtanSeries : QI := ⟨((-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483 : Rat) / (3465 * 2 ^ 520)), ((-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G028082F00AtanShifted : QI := ⟨((156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973 : Rat) / (330448150634765625 * 2 ^ 520)), ((156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G028082F00AtanPositive : QI := ⟨((1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G028082F00AtanValue : QI := ⟨((393896892295 : Rat) / 274877906944), ((787793784591 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f1c2eb73db18d16f : q11EdgeS003G028082F00AtanSeries.lo = N3.frac (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69d3a5a7600fa19b : q11EdgeS003G028082F00AtanSeries.hi = N3.frac (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanSeries_exact : atser q11EdgeS003G028082F00AtanRatio = q11EdgeS003G028082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082F00AtanRatio q11EdgeS003G028082F00AtanDown q11EdgeS003G028082F00AtanUp q11EdgeS003G028082F00AtanH0 q11EdgeS003G028082F00AtanP6 q11EdgeS003G028082F00AtanSeries
    q11EdgeS003G028082F00AtanDown_exact q11EdgeS003G028082F00AtanUp_exact q11EdgeS003G028082F00AtanH0_exact q11EdgeS003G028082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F00AtanDown = N3.frac (-118288851551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082F00AtanUp = N3.frac (-59144425775) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G028082F00AtanH0 = N3.frac (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa6becf092304343
  have hBridge7 : q11EdgeS003G028082F00AtanP6 = N3.frac (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_676e30969d5f3c01
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-118288851551 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118288851550 rfl
  have hBridge11 : q11EdgeS003G028082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-118288851551 : Int) * (8913213788626063965618975075967611183464000300755133867334830623269192620790971987843489877549931915880383034568526399413253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1054333822685114772678533310589901706964860557528643383234302307607618332232367921671017950747275063987731648249095320597018817619005403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanH0) = N3.frac (-1054333822685114772678533310589901706964860557528643383234302307607618332232367921671017950747275063987731648249095320597018817619005403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G028082F00AtanDown) = N3.frac (118288851551) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-118288851551) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (118288851551 : Int) * (7504569496173385611821914936693391951981298258320485916680173722479160161659412358897164246304468051004581711875555709072190681033601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (887706907087016473193881806595074203410573910006726809180367224203228448053683390343481395605974021633303262536897063056070907411149219931965151 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G028082F00AtanDown) * q11EdgeS003G028082F00AtanP6) = N3.frac (887706907087016473193881806595074203410573910006726809180367224203228448053683390343481395605974021633303262536897063056070907411149219931965151) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (887706907087016473193881806595074203410573910006726809180367224203228448053683390343481395605974021633303262536897063056070907411149219931965151 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (68285146699001267168760138968851861800813377692825139167720555707940649850283337718729338123536463202561789425915158696620839031626863071689627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G028082F00AtanDown) * q11EdgeS003G028082F00AtanP6) / (13 : Rat)) = N3.frac (68285146699001267168760138968851861800813377692825139167720555707940649850283337718729338123536463202561789425915158696620839031626863071689627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-1054333822685114772678533310589901706964860557528643383234302307607618332232367921671017950747275063987731648249095320597018817619005403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (68285146699001267168760138968851861800813377692825139167720555707940649850283337718729338123536463202561789425915158696620839031626863071689627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanH0) - (((-q11EdgeS003G028082F00AtanDown) * q11EdgeS003G028082F00AtanP6) / (13 : Rat))) = N3.frac (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-1054333822685114772678533310589901706964860557528643383234302307607618332232367921671017950747275063987731648249095320597018817619005403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (68285146699001267168760138968851861800813377692825139167720555707940649850283337718729338123536463202561789425915158696620839031626863071689627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1274611380736790874937842463228026846270857660062108718998381080062125716797932511688087348048934883853970962683244964545058134603347945433501768017802476911373 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanH0) + (((-q11EdgeS003G028082F00AtanDown) * q11EdgeS003G028082F00AtanP6) / (13 : Rat))) = N3.frac (-1274611380736790874937842463228026846270857660062108718998381080062125716797932511688087348048934883853970962683244964545058134603347945433501768017802476911373) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-59144425775 : Int) * 1099511627776 - (-118288851551 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G028082F00AtanUp - q11EdgeS003G028082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1274611380736790874937842463228026846270857660062108718998381080062125716797932511688087348048934883853970962683244964545058134603347945433501768017802476911373 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanH0) + (((-q11EdgeS003G028082F00AtanDown) * q11EdgeS003G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F00AtanUp - q11EdgeS003G028082F00AtanDown)) = N3.frac (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G028082F00AtanSeries.lo = N3.frac (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1c2eb73db18d16f
  have hBridge53 : q11EdgeS003G028082F00AtanSeries.hi = N3.frac (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69d3a5a7600fa19b
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanH0) - (((-q11EdgeS003G028082F00AtanDown) * q11EdgeS003G028082F00AtanP6) / (13 : Rat))) = q11EdgeS003G028082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G028082F00AtanDown * q11EdgeS003G028082F00AtanH0) + (((-q11EdgeS003G028082F00AtanDown) * q11EdgeS003G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F00AtanUp - q11EdgeS003G028082F00AtanDown)) = q11EdgeS003G028082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c27b77d03098e72b : q11EdgeS003G028082F00AtanShifted.lo = N3.frac (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f145b123d660cac : q11EdgeS003G028082F00AtanShifted.hi = N3.frac (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanShifted_exact : atanS q11EdgeS003G028082F00AtanReduced = q11EdgeS003G028082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082F00AtanReduced q11EdgeS003G028082F00AtanRatio q11EdgeS003G028082F00AtanIndex q11EdgeS003G028082F00AtanSeries q11EdgeS003G028082F00AtanShifted
    q11EdgeS003G028082F00AtanIndex_exact q11EdgeS003G028082F00AtanRatio_exact q11EdgeS003G028082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082F00AtanSeries.lo = N3.frac (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1c2eb73db18d16f
  have hBridge9 : q11EdgeS003G028082F00AtanSeries.hi = N3.frac (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69d3a5a7600fa19b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1274611380737264091004466542009506354033911803464388355705792358276558020248988540391549811579325678167167070373238717745779726653115527847990942178889286026483 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082F00AtanSeries.lo) = N3.frac (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1274611380725974016210997550146289611869624338812689826434046955024398737932830598613076860175218023206855963003176164228722460655015218197773034109216181451533 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082F00AtanSeries.hi) = N3.frac (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082F00AtanShifted.lo = N3.frac (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c27b77d03098e72b
  have hBridge21 : q11EdgeS003G028082F00AtanShifted.hi = N3.frac (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f145b123d660cac
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082F00AtanSeries.lo) = q11EdgeS003G028082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082F00AtanSeries.hi) = q11EdgeS003G028082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c9137f90a61503e9 : q11EdgeS003G028082F00AtanPositive.lo = N3.frac (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d312164615f3d356 : q11EdgeS003G028082F00AtanPositive.hi = N3.frac (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F00AtanPositive_exact : atanP q11EdgeS003G028082F00AtanMagnitude = q11EdgeS003G028082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082F00AtanMagnitude q11EdgeS003G028082F00AtanReduced q11EdgeS003G028082F00AtanShifted q11EdgeS003G028082F00AtanPositive
    q11EdgeS003G028082F00AtanReduced_exact q11EdgeS003G028082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F00AtanMagnitude = N3.frac (583463821482850189941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (583463821482850189941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502545075352850189940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082F00AtanShifted.lo = N3.frac (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c27b77d03098e72b
  have hBridge24 : q11EdgeS003G028082F00AtanShifted.hi = N3.frac (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f145b123d660cac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (156305697542753025416490422906100414479947656992216423245742406554855626522293143148182026714165156532114919141186816159723896273935504113852897127776034903968577302848476291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F00AtanShifted.hi) = N3.frac (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (156305697541676319978138265718107431155257815633982441467637243308018407707470969298642188063024892671325069237607629381650242316847816542964708216519995976340959561451694973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F00AtanShifted.lo) = N3.frac (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082F00AtanPositive.lo = N3.frac (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9137f90a61503e9
  have hBridge46 : q11EdgeS003G028082F00AtanPositive.hi = N3.frac (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d312164615f3d356
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F00AtanShifted.hi) = q11EdgeS003G028082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F00AtanShifted.lo) = q11EdgeS003G028082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082F00AtanValue_exact : atanI q11EdgeS003G028082F00AtanArgument = q11EdgeS003G028082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082F00AtanArgument q11EdgeS003G028082F00AtanMagnitude q11EdgeS003G028082F00AtanPositive q11EdgeS003G028082F00AtanValue
    q11EdgeS003G028082F00AtanMagnitude_exact q11EdgeS003G028082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F00AtanArgument = N3.frac (583463821482850189941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (583463821482850189941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583463821482850189941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F00AtanPositive.lo = N3.frac (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9137f90a61503e9
  have hBridge10 : q11EdgeS003G028082F00AtanPositive.hi = N3.frac (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d312164615f3d356
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1575587569180 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 449000131984319716648996269668314178682736580430899593925767311658407568198353378441264010660924286633749759254180519831810922902355210926996500884611545851765938243453845504 rfl
  have hInt13 : (1625338377723439046119891779237391774514624097925624081207163926266114923799606983975556892339672332043783298243263421871832197222966964763616623793655883876299493445778140029 : Int) * 1099511627776 < ((1575587569180 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 685229713651693441310573960282448927560329888523022355630193147386902792255866354825789076330001503819032476796019044772882856490794077765981833925107238148234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G028082F00AtanPositive.lo) = N3.frac (1575587569180) 1099511627776 := root129_rdn_cert (1575587569180 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1575587569182 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 498620441741653046817480164089109246215493013392708728776463048876566316670548635860524828003383015664028554087871465342804117584968558894653835469722004708716702187957256191 rfl
  have hInt17 : (1625338377724515751563915085653564823629111790433611878516484421857721752362208960120323282793083694570908413581797237602169762360305650157528281601877669247392002861223515267 : Int) * 1099511627776 ≤ (1575587569182 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 635609403894360111142090065861653860027573455561213220779497410168744043783671097406528258987542774788753681962328099261889661808180729798324499339996779291283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G028082F00AtanPositive.hi) = N3.frac (1575587569182) 1099511627776 := root129_rup_cert (1575587569182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082F00AtanValue.lo = N3.frac (393896892295) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G028082F00AtanValue.hi = N3.frac (787793784591) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575587569180 : Int) * 274877906944 = (393896892295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082F00AtanPositive.lo) = q11EdgeS003G028082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575587569182 : Int) * 549755813888 = (787793784591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082F00AtanPositive.hi) = q11EdgeS003G028082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082F00 : EV := ⟨⟨((386000339125 : Rat) / 549755813888), ((386000339127 : Rat) / 549755813888)⟩, ⟨((2307771076831 : Rat) / 2199023255552), ((2307771076833 : Rat) / 2199023255552)⟩, ⟨((393896892295 : Rat) / 274877906944), ((787793784591 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G028082F00AtU_exact : edge q11EdgeS003G028082F00U q11EdgeS003G028082Y = q11EdgeS003G028082F00 := by
  refine q11Edge082_exact q11EdgeS003G028082F00U q11EdgeS003G028082Y q11EdgeS003G028082F00LogArgument q11EdgeS003G028082F00AtanArgument q11EdgeS003G028082F00LogValue q11EdgeS003G028082F00AtanValue q11EdgeS003G028082F00
    q11EdgeS003G028082F00LogArgument_exact q11EdgeS003G028082F00AtanArgument_exact q11EdgeS003G028082F00LogValue_exact q11EdgeS003G028082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F00U = N3.frac (583463821482850189941) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (583463821482850189941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583463821482850189941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082F00LogValue.lo = N3.frac (2307771076831) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082F00LogValue.hi = N3.frac (2307771076833) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2307771076831 : Int) * (2199023255552 : Int) = (2307771076831 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.lo) = N3.frac (2307771076831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2307771076833 : Int) * (2199023255552 : Int) = (2307771076833 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.hi) = N3.frac (2307771076833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082F00AtanValue.lo = N3.frac (393896892295) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G028082F00AtanValue.hi = N3.frac (787793784591) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2307771076831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (108747821279 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.lo) - (1 : Rat)) = N3.frac (108747821279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (583463821482850189941 : Int) * (108747821279 : Int) * (453533279545967812521324707840000 : Int) = (63450419381379353219235071554539 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.lo) - (1 : Rat))) = N3.frac (63450419381379353219235071554539) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (393896892295 : Int) * (88580718661321838383071232 : Int) = (49802566607836028231796875 : Int) * 41248611482475809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.lo) = N3.frac (49802566607836028231796875) (88580718661321838383071232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((63450419381379353219235071554539 : Int) * 88580718661321838383071232 + (49802566607836028231796875 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (318439560413499817766035071554539 : Int) * 453533279545967812521324707840000 * 88580718661321838383071232 := rfl
  have hBridge57 : ((q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.lo)) = N3.frac (318439560413499817766035071554539) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2307771076833 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (108747821281 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.hi) - (1 : Rat)) = N3.frac (108747821281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (583463821482850189941 : Int) * (108747821281 : Int) * (453533279545967812521324707840000 : Int) = (63450419382546280862200771934421 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.hi) - (1 : Rat))) = N3.frac (63450419382546280862200771934421) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (787793784591 : Int) * (177161437322643676766142464 : Int) = (99605133215798492004421875 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.hi) = N3.frac (99605133215798492004421875) (177161437322643676766142464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((63450419382546280862200771934421 : Int) * 177161437322643676766142464 + (99605133215798492004421875 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (318439560414990420393520771934421 : Int) * 453533279545967812521324707840000 * 177161437322643676766142464 := rfl
  have hBridge77 : ((q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.hi)) = N3.frac (318439560414990420393520771934421) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (772000678250 : Int) * 453533279545967812521324707840000 ≤ (318439560413499817766035071554539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87072957881068409472718171275264 rfl
  have hInt80 : (318439560413499817766035071554539 : Int) * 1099511627776 < ((772000678250 : Int)+1) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366460321664899403048606536564735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.lo))) = N3.frac (772000678250) 1099511627776 := root129_rdn_cert (772000678250 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((772000678254 : Int)-1) * 453533279545967812521324707840000 < (318439560414990420393520771934421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365408040557149954756223430557695 rfl
  have hInt84 : (318439560414990420393520771934421 : Int) * 1099511627776 ≤ (772000678254 : Int) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88125238988817857765101277282304 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.hi))) = N3.frac (772000678254) 1099511627776 := root129_rup_cert (772000678254 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082F00.g.lo = N3.frac (386000339125) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (772000678250 : Int) * 549755813888 = (386000339125 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.lo))) = q11EdgeS003G028082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082F00.g.hi = N3.frac (386000339127) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (772000678254 : Int) * 549755813888 = (386000339127 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F00AtanValue.hi))) = q11EdgeS003G028082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082F00.l.lo = N3.frac (2307771076831) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2307771076831 : Int) * 2199023255552 = (2307771076831 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.lo) = q11EdgeS003G028082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082F00.l.hi = N3.frac (2307771076833) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2307771076833 : Int) * 2199023255552 = (2307771076833 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F00LogValue.hi) = q11EdgeS003G028082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082F00.a.lo = N3.frac (393896892295) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (393896892295 : Int) * 274877906944 = (393896892295 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G028082F00AtanValue.lo = q11EdgeS003G028082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082F00.a.hi = N3.frac (787793784591) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (787793784591 : Int) * 549755813888 = (787793784591 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G028082F00AtanValue.hi = q11EdgeS003G028082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082F00_exact : edge (q11EdgeS003G028082X + frequencyEdge 0) q11EdgeS003G028082Y = q11EdgeS003G028082F00 := by
  rw [q11EdgeS003G028082F00U_exact]
  exact q11EdgeS003G028082F00AtU_exact

end Li2Lean.P0.Q11Data
end
