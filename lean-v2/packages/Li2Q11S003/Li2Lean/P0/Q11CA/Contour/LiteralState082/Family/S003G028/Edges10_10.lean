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
def q11EdgeS003G028082F01U : Rat := ((789706878895229234941 : Rat) / 206243057412379045000)
def q11EdgeS003G028082F01LogArgument : Rat := ((630184798049695643217506631489048175273481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082F01AtanArgument : Rat := ((789706878895229234941 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082F01U_exact : q11EdgeS003G028082X + frequencyEdge 1 = q11EdgeS003G028082F01U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 2 + (3 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (789706878895229234941 : Int) * 206243057412379045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G028082X + frequencyEdge 1) = N3.frac (789706878895229234941) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082F01U = N3.frac (789706878895229234941) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (789706878895229234941 : Int) * 206243057412379045000 = (789706878895229234941 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X + frequencyEdge 1) = q11EdgeS003G028082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082F01LogArgument_exact : q11EdgeS003G028082F01U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082F01LogArgument := by
  have hBridge1 : q11EdgeS003G028082F01U = N3.frac (789706878895229234941) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (789706878895229234941 : Int) * (789706878895229234941 : Int) * (42536198730805878937137606755112025000000 : Int) = (623636954574444253240606631489048175273481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082F01U * q11EdgeS003G028082F01U) = N3.frac (623636954574444253240606631489048175273481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01U ^ 2) = (q11EdgeS003G028082F01U * q11EdgeS003G028082F01U) := pow_two q11EdgeS003G028082F01U
  have hBridge8 : (q11EdgeS003G028082F01U ^ 2) = N3.frac (623636954574444253240606631489048175273481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((623636954574444253240606631489048175273481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (630184798049695643217506631489048175273481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082F01U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (630184798049695643217506631489048175273481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082F01LogArgument = N3.frac (630184798049695643217506631489048175273481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (630184798049695643217506631489048175273481 : Int) * 42536198730805878937137606755112025000000 = (630184798049695643217506631489048175273481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082F01U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082F01AtanArgument_exact : q11EdgeS003G028082F01U / q11EdgeS003G028082Y = q11EdgeS003G028082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G028082F01U = N3.frac (789706878895229234941) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (789706878895229234941 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (789706878895229234941 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082F01U / q11EdgeS003G028082Y) = N3.frac (789706878895229234941) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082F01AtanArgument = N3.frac (789706878895229234941) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (789706878895229234941 : Int) * 80918746130000000000 = (789706878895229234941 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082F01U / q11EdgeS003G028082Y) = q11EdgeS003G028082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082F01LogK : Int := 4
def q11EdgeS003G028082F01LogDown : Rat := ((1018096841305 : Rat) / 1099511627776)
def q11EdgeS003G028082F01LogUp : Rat := ((509048420653 : Rat) / 549755813888)
def q11EdgeS003G028082F01LogY : Rat := ((-81414786471 : Rat) / 2117608469081)
theorem q11EdgeS003G028082F01LogK_exact : logRed q11EdgeS003G028082F01LogArgument = q11EdgeS003G028082F01LogK := by
  have hBridge1 : q11EdgeS003G028082F01LogArgument = N3.frac (630184798049695643217506631489048175273481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5790354521901783980983215517187181795079 : Int) * 630184798049695643217506631489048175273481 + (85785601532327731273373901588901111000773 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082F01LogArgument.num = (630184798049695643217506631489048175273481 : Int) ∧ q11EdgeS003G028082F01LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (-5790354521901783980983215517187181795079) (85785601532327731273373901588901111000773) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 630184798049695643217506631489048175273481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (630184798049695643217506631489048175273481 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 630184798049695643217506631489048175273481 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (680579179692894062994201708081792400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (630184798049695643217506631489048175273481 : Int) * 1 * (680579179692894062994201708081792400000000 : Int) = (630184798049695643217506631489048175273481 : Int) * 42536198730805878937137606755112025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082F01LogArgument / pow2z (4 : Int)) = N3.frac (630184798049695643217506631489048175273481) (680579179692894062994201708081792400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (680579179692894062994201708081792400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680579179692894062994201708081792399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (630184798049695643217506631489048175273481 : Int) * 3 ≤ (4 : Int) * 680579179692894062994201708081792400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 831762324622489322324286937860025074179557 rfl
  have hBridge42 : (q11EdgeS003G028082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (680579179692894062994201708081792400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680579179692894062994201708081792399999999 rfl
  have hInt45 : (2 : Int) * 680579179692894062994201708081792400000000 ≤ (630184798049695643217506631489048175273481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529396034763298803664116478303559725820443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G028082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 630184798049695643217506631489048175273481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G028082F01LogDown_exact : rdn (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK) = q11EdgeS003G028082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogArgument = N3.frac (630184798049695643217506631489048175273481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (680579179692894062994201708081792400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (630184798049695643217506631489048175273481 : Int) * 1 * (680579179692894062994201708081792400000000 : Int) = (630184798049695643217506631489048175273481 : Int) * 42536198730805878937137606755112025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK) = N3.frac (630184798049695643217506631489048175273481) (680579179692894062994201708081792400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (680579179692894062994201708081792400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1018096841305 : Int) * 680579179692894062994201708081792400000000 ≤ (630184798049695643217506631489048175273481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27241327071600880489404889072566275808256 rfl
  have hInt18 : (630184798049695643217506631489048175273481 : Int) * 1099511627776 < ((1018096841305 : Int)+1) * 680579179692894062994201708081792400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653337852621293182504796819009226124191743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK)) = N3.frac (1018096841305) 1099511627776 := root129_rdn_cert (1018096841305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F01LogDown = N3.frac (1018096841305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1018096841305 : Int) * 1099511627776 = (1018096841305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK)) = q11EdgeS003G028082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F01LogUp_exact : rup (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK) = q11EdgeS003G028082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogArgument = N3.frac (630184798049695643217506631489048175273481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (680579179692894062994201708081792400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (630184798049695643217506631489048175273481 : Int) * 1 * (680579179692894062994201708081792400000000 : Int) = (630184798049695643217506631489048175273481 : Int) * 42536198730805878937137606755112025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK) = N3.frac (630184798049695643217506631489048175273481) (680579179692894062994201708081792400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (680579179692894062994201708081792400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1018096841306 : Int)-1) * 680579179692894062994201708081792400000000 < (630184798049695643217506631489048175273481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27241327071600880489404889072566275808255 rfl
  have hInt18 : (630184798049695643217506631489048175273481 : Int) * 1099511627776 ≤ (1018096841306 : Int) * 680579179692894062994201708081792400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653337852621293182504796819009226124191744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK)) = N3.frac (1018096841306) 1099511627776 := root129_rup_cert (1018096841306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F01LogUp = N3.frac (509048420653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1018096841306 : Int) * 549755813888 = (509048420653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082F01LogArgument / pow2z q11EdgeS003G028082F01LogK)) = q11EdgeS003G028082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F01LogY_exact : logCoordinate q11EdgeS003G028082F01LogDown = q11EdgeS003G028082F01LogY := by
  have hBridge1 : q11EdgeS003G028082F01LogDown = N3.frac (1018096841305) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1018096841305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-81414786471 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082F01LogDown - (1 : Rat)) = N3.frac (-81414786471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1018096841305 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2117608469081 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082F01LogDown + (1 : Rat)) = N3.frac (2117608469081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-81414786471 : Int) * 1099511627776 * (2117608469081 : Int) = (-81414786471 : Int) * 1099511627776 * (2117608469081 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082F01LogDown - (1 : Rat)) / (q11EdgeS003G028082F01LogDown + (1 : Rat))) = N3.frac (-81414786471) (2117608469081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082F01LogDown = ((q11EdgeS003G028082F01LogDown - (1 : Rat)) / (q11EdgeS003G028082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082F01LogDown = N3.frac (-81414786471) (2117608469081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt23 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-81414786471 : Int) * 2117608469081 = (-81414786471 : Int) * 2117608469081 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082F01LogDown = q11EdgeS003G028082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082F01LogH0 : Rat := ((99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076 : Rat) / 99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055)
def q11EdgeS003G028082F01LogH1 : Rat := ((22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943 : Rat) / 66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765)
def q11EdgeS003G028082F01LogH2 : Rat := ((992945691423662811880555971808739271200010520204667528876695246430852317856 : Rat) / 4959486137451695602217022283726743115857284740537467487688969590933832276455)
def q11EdgeS003G028082F01LogH3 : Rat := ((31635661126658679056634942723241385400772842553393 : Rat) / 221195020479006646972733372733006171620956907989931)
def q11EdgeS003G028082F01LogH4 : Rat := ((49386577218664408584534740 : Rat) / 443942297204034076765471539)
def q11EdgeS003G028082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F01LogP1 : Rat := ((6628367456118524633841 : Rat) / 4484265628323576532984561)
def q11EdgeS003G028082F01LogP2 : Rat := ((43935255133331161587386049445819143122413281 : Rat) / 20108638225364240633884852066636924692814264362721)
def q11EdgeS003G028082F01LogP3 : Rat := ((291219015302036622363895981816814579369287650869475543570800442321 : Rat) / 90172475226394465494854950613213511197405177100681227048890356198796950481)
def q11EdgeS003G028082F01LogP4 : Rat := ((1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961 : Rat) / 404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841)
def q11EdgeS003G028082F01LogP5 : Rat := ((12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201 : Rat) / 1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801)
def q11EdgeS003G028082F01LogP6 : Rat := ((84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041 : Rat) / 8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361)
theorem q11EdgeS003G028082F01LogH6_exact : hsum (q11EdgeS003G028082F01LogY ^ 2) 6 0 = q11EdgeS003G028082F01LogH6 := by
  have hBridge1 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt2 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge6 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge8 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082F01LogH5_exact : hsum (q11EdgeS003G028082F01LogY ^ 2) 5 1 = q11EdgeS003G028082F01LogH5 := by
  have hBridge1 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt2 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge6 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge8 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6628367456118524633841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4484265628323576532984561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH6)) = q11EdgeS003G028082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 5 0 q11EdgeS003G028082F01LogH6 q11EdgeS003G028082F01LogH5 q11EdgeS003G028082F01LogH6_exact hBridge32
theorem q11EdgeS003G028082F01LogH4_exact : hsum (q11EdgeS003G028082F01LogY ^ 2) 4 2 = q11EdgeS003G028082F01LogH4 := by
  have hBridge1 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt2 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge6 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge8 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogH4 = N3.frac (49386577218664408584534740) (443942297204034076765471539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49326921911559341862830171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6628367456118524633841 : Int) * (1 : Int) * (49326921911559341862830171 : Int) = (6628367456118524633841 : Int) * 4484265628323576532984561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH5) = N3.frac (6628367456118524633841) (49326921911559341862830171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49326921911559341862830171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443942297204034076765471539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49326921911559341862830171 + (6628367456118524633841 : Int) * 9) * (443942297204034076765471539 : Int) = (49386577218664408584534740 : Int) * 9 * 49326921911559341862830171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH5)) = N3.frac (49386577218664408584534740) (443942297204034076765471539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443942297204034076765471539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443942297204034076765471539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49386577218664408584534740 : Int) * 443942297204034076765471539 = (49386577218664408584534740 : Int) * 443942297204034076765471539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH5)) = q11EdgeS003G028082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 4 1 q11EdgeS003G028082F01LogH5 q11EdgeS003G028082F01LogH4 q11EdgeS003G028082F01LogH5_exact hBridge32
theorem q11EdgeS003G028082F01LogH3_exact : hsum (q11EdgeS003G028082F01LogY ^ 2) 3 3 = q11EdgeS003G028082F01LogH3 := by
  have hBridge1 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt2 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge6 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge8 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogH3 = N3.frac (31635661126658679056634942723241385400772842553393) (221195020479006646972733372733006171620956907989931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F01LogH4 = N3.frac (49386577218664408584534740) (443942297204034076765471539) := rfl
  have hInt19 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (443942297204034076765471539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221195020479006646972733372733006171620956907989931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6628367456118524633841 : Int) * (49386577218664408584534740 : Int) * (221195020479006646972733372733006171620956907989931 : Int) = (36372486800586631958746618526218026350427126260 : Int) * 4484265628323576532984561 * 443942297204034076765471539 := rfl
  have hBridge23 : ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH4) = N3.frac (36372486800586631958746618526218026350427126260) (221195020479006646972733372733006171620956907989931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221195020479006646972733372733006171620956907989931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221195020479006646972733372733006171620956907989931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221195020479006646972733372733006171620956907989931 + (36372486800586631958746618526218026350427126260 : Int) * 7) * (221195020479006646972733372733006171620956907989931 : Int) = (31635661126658679056634942723241385400772842553393 : Int) * 7 * 221195020479006646972733372733006171620956907989931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH4)) = N3.frac (31635661126658679056634942723241385400772842553393) (221195020479006646972733372733006171620956907989931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221195020479006646972733372733006171620956907989931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221195020479006646972733372733006171620956907989931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31635661126658679056634942723241385400772842553393 : Int) * 221195020479006646972733372733006171620956907989931 = (31635661126658679056634942723241385400772842553393 : Int) * 221195020479006646972733372733006171620956907989931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH4)) = q11EdgeS003G028082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 3 2 q11EdgeS003G028082F01LogH4 q11EdgeS003G028082F01LogH3 q11EdgeS003G028082F01LogH4_exact hBridge32
theorem q11EdgeS003G028082F01LogH2_exact : hsum (q11EdgeS003G028082F01LogY ^ 2) 2 4 = q11EdgeS003G028082F01LogH2 := by
  have hBridge1 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt2 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge6 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge8 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogH2 = N3.frac (992945691423662811880555971808739271200010520204667528876695246430852317856) (4959486137451695602217022283726743115857284740537467487688969590933832276455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F01LogH3 = N3.frac (31635661126658679056634942723241385400772842553393) (221195020479006646972733372733006171620956907989931) := rfl
  have hInt19 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221195020479006646972733372733006171620956907989931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (991897227490339120443404456745348623171456948107493497537793918186766455291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6628367456118524633841 : Int) * (31635661126658679056634942723241385400772842553393 : Int) * (991897227490339120443404456745348623171456948107493497537793918186766455291 : Int) = (209692786664738287430303012678129605710714419434806267780265648817172513 : Int) * 4484265628323576532984561 * 221195020479006646972733372733006171620956907989931 := rfl
  have hBridge23 : ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH3) = N3.frac (209692786664738287430303012678129605710714419434806267780265648817172513) (991897227490339120443404456745348623171456948107493497537793918186766455291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (991897227490339120443404456745348623171456948107493497537793918186766455291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4959486137451695602217022283726743115857284740537467487688969590933832276455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 991897227490339120443404456745348623171456948107493497537793918186766455291 + (209692786664738287430303012678129605710714419434806267780265648817172513 : Int) * 5) * (4959486137451695602217022283726743115857284740537467487688969590933832276455 : Int) = (992945691423662811880555971808739271200010520204667528876695246430852317856 : Int) * 5 * 991897227490339120443404456745348623171456948107493497537793918186766455291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH3)) = N3.frac (992945691423662811880555971808739271200010520204667528876695246430852317856) (4959486137451695602217022283726743115857284740537467487688969590933832276455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4959486137451695602217022283726743115857284740537467487688969590933832276455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4959486137451695602217022283726743115857284740537467487688969590933832276455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (992945691423662811880555971808739271200010520204667528876695246430852317856 : Int) * 4959486137451695602217022283726743115857284740537467487688969590933832276455 = (992945691423662811880555971808739271200010520204667528876695246430852317856 : Int) * 4959486137451695602217022283726743115857284740537467487688969590933832276455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH3)) = q11EdgeS003G028082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 2 3 q11EdgeS003G028082F01LogH3 q11EdgeS003G028082F01LogH2 q11EdgeS003G028082F01LogH3_exact hBridge32
theorem q11EdgeS003G028082F01LogH1_exact : hsum (q11EdgeS003G028082F01LogY ^ 2) 1 5 = q11EdgeS003G028082F01LogH1 := by
  have hBridge1 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt2 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge6 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge8 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogH1 = N3.frac (22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943) (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F01LogH2 = N3.frac (992945691423662811880555971808739271200010520204667528876695246430852317856) (4959486137451695602217022283726743115857284740537467487688969590933832276455) := rfl
  have hInt19 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4959486137451695602217022283726743115857284740537467487688969590933832276455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22239653220321895429082165234886512354573856965173324033382357158519263501658517867644378993998811255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6628367456118524633841 : Int) * (992945691423662811880555971808739271200010520204667528876695246430852317856 : Int) * (22239653220321895429082165234886512354573856965173324033382357158519263501658517867644378993998811255 : Int) = (6581608906725713415086515571504692202797444539585067151288833159511414256140240127435428546164896 : Int) * 4484265628323576532984561 * 4959486137451695602217022283726743115857284740537467487688969590933832276455 := rfl
  have hBridge23 : ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH2) = N3.frac (6581608906725713415086515571504692202797444539585067151288833159511414256140240127435428546164896) (22239653220321895429082165234886512354573856965173324033382357158519263501658517867644378993998811255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22239653220321895429082165234886512354573856965173324033382357158519263501658517867644378993998811255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22239653220321895429082165234886512354573856965173324033382357158519263501658517867644378993998811255 + (6581608906725713415086515571504692202797444539585067151288833159511414256140240127435428546164896 : Int) * 3) * (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 : Int) = (22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943 : Int) * 3 * 22239653220321895429082165234886512354573856965173324033382357158519263501658517867644378993998811255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH2)) = N3.frac (22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943) (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943 : Int) * 66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 = (22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943 : Int) * 66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH2)) = q11EdgeS003G028082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 1 4 q11EdgeS003G028082F01LogH2 q11EdgeS003G028082F01LogH1 q11EdgeS003G028082F01LogH2_exact hBridge32
theorem q11EdgeS003G028082F01LogH0_exact : hsum (q11EdgeS003G028082F01LogY ^ 2) 0 6 = q11EdgeS003G028082F01LogH0 := by
  have hBridge1 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt2 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge6 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge8 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F01LogH0 = N3.frac (99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076) (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F01LogH1 = N3.frac (22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943) (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765) := rfl
  have hInt19 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6628367456118524633841 : Int) * (22259398047042072569327424781601026431182249298792079234836223657997797744426938588026685279637305943 : Int) * (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) = (49181156535933972628122312791684478094174325302832625731213305526503299849832365231809750187208211538534182462725922739021 : Int) * 4484265628323576532984561 * 66718959660965686287246495704659537063721570895519972100147071475557790504975553602933136981996433765 := rfl
  have hBridge23 : ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH1) = N3.frac (49181156535933972628122312791684478094174325302832625731213305526503299849832365231809750187208211538534182462725922739021) (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 + (49181156535933972628122312791684478094174325302832625731213305526503299849832365231809750187208211538534182462725922739021 : Int) * 1) * (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) = (99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076 : Int) * 1 * 99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH1)) = N3.frac (99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076) (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076 : Int) * 99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 = (99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076 : Int) * 99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F01LogY ^ 2) * q11EdgeS003G028082F01LogH1)) = q11EdgeS003G028082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 0 5 q11EdgeS003G028082F01LogH1 q11EdgeS003G028082F01LogH0 q11EdgeS003G028082F01LogH1_exact hBridge32
theorem q11EdgeS003G028082F01LogP0_exact : (q11EdgeS003G028082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F01LogP0 := by
  have hBridge1 : q11EdgeS003G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082F01LogP1_exact : (q11EdgeS003G028082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F01LogP1 := by
  have hBridge1 : q11EdgeS003G028082F01LogP1 = N3.frac (6628367456118524633841) (4484265628323576532984561) := rfl
  have hBridge2 : q11EdgeS003G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt4 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge8 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge10 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6628367456118524633841 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 1 * 4484265628323576532984561 := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogP0 * (q11EdgeS003G028082F01LogY ^ 2)) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6628367456118524633841 : Int) * 4484265628323576532984561 = (6628367456118524633841 : Int) * 4484265628323576532984561 := rfl
  have hBridge19 : (q11EdgeS003G028082F01LogP0 * (q11EdgeS003G028082F01LogY ^ 2)) = q11EdgeS003G028082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 0 q11EdgeS003G028082F01LogP0 q11EdgeS003G028082F01LogP1 q11EdgeS003G028082F01LogP0_exact hBridge19
theorem q11EdgeS003G028082F01LogP2_exact : (q11EdgeS003G028082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F01LogP2 := by
  have hBridge1 : q11EdgeS003G028082F01LogP2 = N3.frac (43935255133331161587386049445819143122413281) (20108638225364240633884852066636924692814264362721) := rfl
  have hBridge2 : q11EdgeS003G028082F01LogP1 = N3.frac (6628367456118524633841) (4484265628323576532984561) := rfl
  have hBridge3 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt4 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge8 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge10 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge9.trans hBridge8
  have hInt11 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20108638225364240633884852066636924692814264362721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6628367456118524633841 : Int) * (6628367456118524633841 : Int) * (20108638225364240633884852066636924692814264362721 : Int) = (43935255133331161587386049445819143122413281 : Int) * 4484265628323576532984561 * 4484265628323576532984561 := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogP1 * (q11EdgeS003G028082F01LogY ^ 2)) = N3.frac (43935255133331161587386049445819143122413281) (20108638225364240633884852066636924692814264362721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20108638225364240633884852066636924692814264362721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20108638225364240633884852066636924692814264362721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43935255133331161587386049445819143122413281 : Int) * 20108638225364240633884852066636924692814264362721 = (43935255133331161587386049445819143122413281 : Int) * 20108638225364240633884852066636924692814264362721 := rfl
  have hBridge19 : (q11EdgeS003G028082F01LogP1 * (q11EdgeS003G028082F01LogY ^ 2)) = q11EdgeS003G028082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 1 q11EdgeS003G028082F01LogP1 q11EdgeS003G028082F01LogP2 q11EdgeS003G028082F01LogP1_exact hBridge19
theorem q11EdgeS003G028082F01LogP3_exact : (q11EdgeS003G028082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F01LogP3 := by
  have hBridge1 : q11EdgeS003G028082F01LogP3 = N3.frac (291219015302036622363895981816814579369287650869475543570800442321) (90172475226394465494854950613213511197405177100681227048890356198796950481) := rfl
  have hBridge2 : q11EdgeS003G028082F01LogP2 = N3.frac (43935255133331161587386049445819143122413281) (20108638225364240633884852066636924692814264362721) := rfl
  have hBridge3 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt4 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge8 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge10 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge9.trans hBridge8
  have hInt11 : (20108638225364240633884852066636924692814264362721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90172475226394465494854950613213511197405177100681227048890356198796950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43935255133331161587386049445819143122413281 : Int) * (6628367456118524633841 : Int) * (90172475226394465494854950613213511197405177100681227048890356198796950481 : Int) = (291219015302036622363895981816814579369287650869475543570800442321 : Int) * 20108638225364240633884852066636924692814264362721 * 4484265628323576532984561 := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogP2 * (q11EdgeS003G028082F01LogY ^ 2)) = N3.frac (291219015302036622363895981816814579369287650869475543570800442321) (90172475226394465494854950613213511197405177100681227048890356198796950481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90172475226394465494854950613213511197405177100681227048890356198796950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90172475226394465494854950613213511197405177100681227048890356198796950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291219015302036622363895981816814579369287650869475543570800442321 : Int) * 90172475226394465494854950613213511197405177100681227048890356198796950481 = (291219015302036622363895981816814579369287650869475543570800442321 : Int) * 90172475226394465494854950613213511197405177100681227048890356198796950481 := rfl
  have hBridge19 : (q11EdgeS003G028082F01LogP2 * (q11EdgeS003G028082F01LogY ^ 2)) = q11EdgeS003G028082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 2 q11EdgeS003G028082F01LogP2 q11EdgeS003G028082F01LogP3 q11EdgeS003G028082F01LogP2_exact hBridge19
theorem q11EdgeS003G028082F01LogP4_exact : (q11EdgeS003G028082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F01LogP4 := by
  have hBridge1 : q11EdgeS003G028082F01LogP4 = N3.frac (1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961) (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841) := rfl
  have hBridge2 : q11EdgeS003G028082F01LogP3 = N3.frac (291219015302036622363895981816814579369287650869475543570800442321) (90172475226394465494854950613213511197405177100681227048890356198796950481) := rfl
  have hBridge3 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt4 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge8 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge10 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge9.trans hBridge8
  have hInt11 : (90172475226394465494854950613213511197405177100681227048890356198796950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291219015302036622363895981816814579369287650869475543570800442321 : Int) * (6628367456118524633841 : Int) * (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 : Int) = (1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961 : Int) * 90172475226394465494854950613213511197405177100681227048890356198796950481 * 4484265628323576532984561 := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogP3 * (q11EdgeS003G028082F01LogY ^ 2)) = N3.frac (1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961) (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961 : Int) * 404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 = (1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961 : Int) * 404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 := rfl
  have hBridge19 : (q11EdgeS003G028082F01LogP3 * (q11EdgeS003G028082F01LogY ^ 2)) = q11EdgeS003G028082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 3 q11EdgeS003G028082F01LogP3 q11EdgeS003G028082F01LogP4 q11EdgeS003G028082F01LogP3_exact hBridge19
theorem q11EdgeS003G028082F01LogP5_exact : (q11EdgeS003G028082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F01LogP5 := by
  have hBridge1 : q11EdgeS003G028082F01LogP5 = N3.frac (12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201) (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801) := rfl
  have hBridge2 : q11EdgeS003G028082F01LogP4 = N3.frac (1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961) (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841) := rfl
  have hBridge3 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt4 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge8 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge10 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge9.trans hBridge8
  have hInt11 : (404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1930306643630902185353220381930994674580764412882657048332911317836355069461377365184961 : Int) * (6628367456118524633841 : Int) * (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 : Int) = (12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201 : Int) * 404357331278579916892403004270663860992251944821333164243315584700350245484700324866261436254523841 * 4484265628323576532984561 := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogP4 * (q11EdgeS003G028082F01LogY ^ 2)) = N3.frac (12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201) (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201 : Int) * 1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 = (12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201 : Int) * 1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 := rfl
  have hBridge19 : (q11EdgeS003G028082F01LogP4 * (q11EdgeS003G028082F01LogY ^ 2)) = q11EdgeS003G028082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 4 q11EdgeS003G028082F01LogP4 q11EdgeS003G028082F01LogP5 q11EdgeS003G028082F01LogP4_exact hBridge19
theorem q11EdgeS003G028082F01LogP6_exact : (q11EdgeS003G028082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F01LogP6 := by
  have hBridge1 : q11EdgeS003G028082F01LogP6 = N3.frac (84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041) (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361) := rfl
  have hBridge2 : q11EdgeS003G028082F01LogP5 = N3.frac (12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201) (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801) := rfl
  have hBridge3 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hInt4 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge8 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge10 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge9.trans hBridge8
  have hInt11 : (1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12794781736972450609451768200658772697718998594287957178197688702833404429494491933292996786329288843764865201 : Int) * (6628367456118524633841 : Int) * (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 : Int) = (84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041 : Int) * 1813245682213185757313711840208737063413109166243788954370713617176178347987858493685659383682234595602066267722289659418801 * 4484265628323576532984561 := rfl
  have hBridge15 : (q11EdgeS003G028082F01LogP5 * (q11EdgeS003G028082F01LogY ^ 2)) = N3.frac (84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041) (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041 : Int) * 8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 = (84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041 : Int) * 8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 := rfl
  have hBridge19 : (q11EdgeS003G028082F01LogP5 * (q11EdgeS003G028082F01LogY ^ 2)) = q11EdgeS003G028082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01LogY ^ 2) 5 q11EdgeS003G028082F01LogP5 q11EdgeS003G028082F01LogP6 q11EdgeS003G028082F01LogP5_exact hBridge19
def q11EdgeS003G028082F01LogPositive : QI := ⟨((2963906939867 : Rat) / 1099511627776), ((2963906939869 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082F01LogPositive_exact : logPos q11EdgeS003G028082F01LogArgument q11EdgeS003G028082F01LogK = q11EdgeS003G028082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082F01LogArgument q11EdgeS003G028082F01LogK q11EdgeS003G028082F01LogDown q11EdgeS003G028082F01LogUp q11EdgeS003G028082F01LogY q11EdgeS003G028082F01LogH0 q11EdgeS003G028082F01LogP6 q11EdgeS003G028082F01LogPositive
    q11EdgeS003G028082F01LogDown_exact q11EdgeS003G028082F01LogUp_exact q11EdgeS003G028082F01LogY_exact q11EdgeS003G028082F01LogH0_exact q11EdgeS003G028082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F01LogDown = N3.frac (1018096841305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082F01LogUp = N3.frac (509048420653) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G028082F01LogY = N3.frac (-81414786471) (2117608469081) := rfl
  have hBridge7 : q11EdgeS003G028082F01LogH0 = N3.frac (99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076) (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055) := rfl
  have hBridge8 : q11EdgeS003G028082F01LogP6 = N3.frac (84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041) (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1018096841305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1018096841304 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2117608469081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2117608469080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-81414786471 : Int) * 1 < (0 : Int) * 2117608469081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81414786470 rfl
  have hBridge16 : q11EdgeS003G028082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082F01LogY) = N3.frac (81414786471) (2117608469081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-81414786471) (2117608469081))
  have hInt18 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-81414786471 : Int) * (99777693678261150624882273524272222965815178468711225116120462250216312439182049517943075852710110969652178907188657190773076 : Int) * (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 : Int) = (-8123379625384478152699558518491639668438345087480881147389759614015177250797027735399484003681349931256946906868654652100008693955854796 : Int) * 2117608469081 * 99728512521725216652254151211480538487721004143408392490389248944689809139332217152711266102522902758113644724725931268034055 := rfl
  have hBridge22 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0) = N3.frac (-8123379625384478152699558518491639668438345087480881147389759614015177250797027735399484003681349931256946906868654652100008693955854796) (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8123379625384478152699558518491639668438345087480881147389759614015177250797027735399484003681349931256946906868654652100008693955854796 : Int) * (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 : Int) = (-16246759250768956305399117036983279336876690174961762294779519228030354501594055470798968007362699862513893813737309304200017387911709592 : Int) * 1 * 211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) = N3.frac (-16246759250768956305399117036983279336876690174961762294779519228030354501594055470798968007362699862513893813737309304200017387911709592) (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17218433893566957740497900067707710318019715919172308230415045946235317601421223510148414478536800871130748033790060016438106175604860125346403814178178552949241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81414786471 : Int) * (84808514873487840408707640023292014830195024164269634936984326370941561551963368381123124968337524513104169689196455559849247867041 : Int) * (17218433893566957740497900067707710318019715919172308230415045946235317601421223510148414478536800871130748033790060016438106175604860125346403814178178552949241 : Int) = (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311 : Int) * 2117608469081 * 8131075288454723611200795332293528854461688536985592995812302313556019837595004397058453170728732179197627079038212999815883774981149992545166131361 := rfl
  have hBridge32 : ((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) = N3.frac (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311) (17218433893566957740497900067707710318019715919172308230415045946235317601421223510148414478536800871130748033790060016438106175604860125346403814178178552949241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2117608469081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-81414786471 : Int) * (-81414786471 : Int) * (4484265628323576532984561 : Int) = (6628367456118524633841 : Int) * 2117608469081 * 2117608469081 := rfl
  have hBridge37 : (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) = N3.frac (6628367456118524633841) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082F01LogY ^ 2) = (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogY) := pow_two q11EdgeS003G028082F01LogY
  have hBridge39 : (q11EdgeS003G028082F01LogY ^ 2) = N3.frac (6628367456118524633841) (4484265628323576532984561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4484265628323576532984561 - (6628367456118524633841 : Int) * 1) * (4484265628323576532984561 : Int) = (4477637260867458008350720 : Int) * 1 * 4484265628323576532984561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2)) = N3.frac (4477637260867458008350720) (4484265628323576532984561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17218433893566957740497900067707710318019715919172308230415045946235317601421223510148414478536800871130748033790060016438106175604860125346403814178178552949241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4484265628323576532984561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17192982656658827824511198691685921866930160881796171613377439289706932231744236568549771159624346913860349900798414649721936542707437157406717502396783992504320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4477637260867458008350720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311 : Int) * 4484265628323576532984561 * (17192982656658827824511198691685921866930160881796171613377439289706932231744236568549771159624346913860349900798414649721936542707437157406717502396783992504320 : Int) = (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311 : Int) * 17218433893566957740497900067707710318019715919172308230415045946235317601421223510148414478536800871130748033790060016438106175604860125346403814178178552949241 * (4477637260867458008350720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))) = N3.frac (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311) (17192982656658827824511198691685921866930160881796171613377439289706932231744236568549771159624346913860349900798414649721936542707437157406717502396783992504320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17192982656658827824511198691685921866930160881796171613377439289706932231744236568549771159624346913860349900798414649721936542707437157406717502396783992504320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311 : Int) * (8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 : Int) = (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311 : Int) * 1 * 17192982656658827824511198691685921866930160881796171613377439289706932231744236568549771159624346913860349900798414649721936542707437157406717502396783992504320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2)))) = N3.frac (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311) (8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G028082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G028082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G028082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((509048420653 : Int) * 1099511627776 - (1018096841305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G028082F01LogUp - q11EdgeS003G028082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1018096841305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1018096841305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1018096841305 : Int) = (1 : Int) * 1099511627776 * (1018096841305 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082F01LogUp - q11EdgeS003G028082F01LogDown) / q11EdgeS003G028082F01LogDown) = N3.frac (1) (1018096841305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18912280922324710606962318560854514053623176969975788774715183218677625454918660225404748275586781605246384890878256114694130196978180873147389252636462391754752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16246759250768956305399117036983279336876690174961762294779519228030354501594055470798968007362699862513893813737309304200017387911709592 : Int) * 8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 - (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311 : Int) * 211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455) * (18912280922324710606962318560854514053623176969975788774715183218677625454918660225404748275586781605246384890878256114694130196978180873147389252636462391754752 : Int) = (-1454941891791722891714121691069755745379229661497238203659380541463068454302466123434713845208382643227320350683467992768421967604825836855185665315993620407209 : Int) * 211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 * 8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) = N3.frac (-1454941891791722891714121691069755745379229661497238203659380541463068454302466123434713845208382643227320350683467992768421967604825836855185665315993620407209) (18912280922324710606962318560854514053623176969975788774715183218677625454918660225404748275586781605246384890878256114694130196978180873147389252636462391754752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18912280922324710606962318560854514053623176969975788774715183218677625454918660225404748275586781605246384890878256114694130196978180873147389252636462391754752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1454941891791722891714121691069755745379229661497238203659380541463068454302466123434713845208382643227320350683467992768421967604825836855185665315993620407209 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 18912280922324710606962318560854514053623176969975788774715183218677625454918660225404748275586781605246384890878256114694130196978180873147389252636462391754752) * (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 : Int) = (24309651806486290877219820552274748251365412711491695146427690468407594438605802331329444406532473738441490970269956377543232570089037147519845611401708924545905432446972805443 : Int) * 18912280922324710606962318560854514053623176969975788774715183218677625454918660225404748275586781605246384890878256114694130196978180873147389252636462391754752 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) + ((q11EdgeS003G028082F01LogK : Rat) * L2.lo)) = N3.frac (24309651806486290877219820552274748251365412711491695146427690468407594438605802331329444406532473738441490970269956377543232570089037147519845611401708924545905432446972805443) (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16246759250768956305399117036983279336876690174961762294779519228030354501594055470798968007362699862513893813737309304200017387911709592 : Int) * 8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 + (6904667129347640105889857881562652853879693215620697556063700472163981572972401007563052166457448194091104216625679864975167276045095213602311 : Int) * 211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455) * (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 : Int) = (-7274709458958614306667931609700696397319274913107828232943651963659996038110920229565974620649091049749454091353479693837817072259172154822248253587873402785203 : Int) * 211185942724855874787932961094670384578408374500771103798940354463545981575963378587414352999784733701349267656944010979803624281122553455 * 8596491328329413912255599345842960933465080440898085806688719644853466115872118284274885579812173456930174950399207324860968271353718578703358751198391996252160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) = N3.frac (-7274709458958614306667931609700696397319274913107828232943651963659996038110920229565974620649091049749454091353479693837817072259172154822248253587873402785203) (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1018096841305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7274709458958614306667931609700696397319274913107828232943651963659996038110920229565974620649091049749454091353479693837817072259172154822248253587873402785203 : Int) * 1018096841305 + (1 : Int) * 94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760) * (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 : Int) = (-7274709458865733746808405454587465753777049027753433945203406744577933171486861081783730140574686050239942418901653606346220264634332834984583702956732353678771 : Int) * 94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 * 1018096841305 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) + ((q11EdgeS003G028082F01LogUp - q11EdgeS003G028082F01LogDown) / q11EdgeS003G028082F01LogDown)) = N3.frac (-7274709458865733746808405454587465753777049027753433945203406744577933171486861081783730140574686050239942418901653606346220264634332834984583702956732353678771) (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7274709458865733746808405454587465753777049027753433945203406744577933171486861081783730140574686050239942418901653606346220264634332834984583702956732353678771 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760) * (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 : Int) = (24309651806495148672185607354491068974446843685588932481076391135038999780280585389473383576851611347008228555340320565699438440832537043720524172379911683890027535666265374397 : Int) * 94561404611623553034811592804272570268115884849878943873575916093388127274593301127023741377933908026231924454391280573470650984890904365736946263182311958773760 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) + ((q11EdgeS003G028082F01LogUp - q11EdgeS003G028082F01LogDown) / q11EdgeS003G028082F01LogDown)) + ((q11EdgeS003G028082F01LogK : Rat) * L2.hi)) = N3.frac (24309651806495148672185607354491068974446843685588932481076391135038999780280585389473383576851611347008228555340320565699438440832537043720524172379911683890027535666265374397) (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2963906939867 : Int) * 9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 ≤ (24309651806486290877219820552274748251365412711491695146427690468407594438605802331329444406532473738441490970269956377543232570089037147519845611401708924545905432446972805443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6190729642750510115804368936876846220347504154953662605241068231234084537449082366846961525233652281735171866306542087959399513565272853976541555935501073532276116238282784768 rfl
  have hInt115 : (24309651806486290877219820552274748251365412711491695146427690468407594438605802331329444406532473738441490970269956377543232570089037147519845611401708924545905432446972805443 : Int) * 1099511627776 < ((2963906939867 : Int)+1) * 9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2827348647389980705539204900810891270126804321482851664928754089073468493956681366733030900487888934755757208399657612727117342141028297846211040269477102467723883761717215231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) + ((q11EdgeS003G028082F01LogK : Rat) * L2.lo))) = N3.frac (2963906939867) 1099511627776 := root129_rdn_cert (2963906939867 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2963906939869 : Int)-1) * 9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 < (24309651806495148672185607354491068974446843685588932481076391135038999780280585389473383576851611347008228555340320565699438440832537043720524172379911683890027535666265374397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6911899913948324427905357808134613658911909602709663426344059738228701777553129099588866499265675555799646808366999484625908900754094239042779741161010745877338494031544451071 rfl
  have hInt119 : (24309651806495148672185607354491068974446843685588932481076391135038999780280585389473383576851611347008228555340320565699438440832537043720524172379911683890027535666265374397 : Int) * 1099511627776 ≤ (2963906939869 : Int) * 9018078290140490821343573837687737490474308476436514270169822320307553031405763733579992425721541216490929074706199700686516855706301151822752596204978176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2106178376192166393438216029553123831562398873726850843825762582078851253852634633991125926455865660691282266339200216060607954952206912779972855043967430122661505968455548928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) + ((q11EdgeS003G028082F01LogUp - q11EdgeS003G028082F01LogDown) / q11EdgeS003G028082F01LogDown)) + ((q11EdgeS003G028082F01LogK : Rat) * L2.hi))) = N3.frac (2963906939869) 1099511627776 := root129_rup_cert (2963906939869 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082F01LogPositive.lo = N3.frac (2963906939867) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G028082F01LogPositive.hi = N3.frac (2963906939869) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2963906939867 : Int) * 1099511627776 = (2963906939867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) + ((q11EdgeS003G028082F01LogK : Rat) * L2.lo))) = q11EdgeS003G028082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2963906939869 : Int) * 1099511627776 = (2963906939869 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082F01LogY * q11EdgeS003G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F01LogY) * q11EdgeS003G028082F01LogP6) / ((1 : Rat) - (q11EdgeS003G028082F01LogY ^ 2))))) + ((q11EdgeS003G028082F01LogUp - q11EdgeS003G028082F01LogDown) / q11EdgeS003G028082F01LogDown)) + ((q11EdgeS003G028082F01LogK : Rat) * L2.hi))) = q11EdgeS003G028082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082F01LogValue : QI := ⟨((2963906939867 : Rat) / 1099511627776), ((2963906939869 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082F01LogValue_exact : logI q11EdgeS003G028082F01LogArgument = q11EdgeS003G028082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082F01LogArgument q11EdgeS003G028082F01LogK q11EdgeS003G028082F01LogPositive q11EdgeS003G028082F01LogValue q11EdgeS003G028082F01LogK_exact q11EdgeS003G028082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F01LogArgument = N3.frac (630184798049695643217506631489048175273481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (630184798049695643217506631489048175273481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630184798049695643217506631489048175273480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F01LogPositive.lo = N3.frac (2963906939867) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082F01LogPositive.hi = N3.frac (2963906939869) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G028082F01LogValue.lo = N3.frac (2963906939867) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082F01LogValue.hi = N3.frac (2963906939869) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2963906939867 : Int) * 1099511627776 = (2963906939867 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082F01LogPositive.lo = q11EdgeS003G028082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2963906939869 : Int) * 1099511627776 = (2963906939869 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G028082F01LogPositive.hi = q11EdgeS003G028082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082F01AtanMagnitude : Rat := ((789706878895229234941 : Rat) / 80918746130000000000)
def q11EdgeS003G028082F01AtanReduced : Rat := ((80918746130000000000 : Rat) / 789706878895229234941)
def q11EdgeS003G028082F01AtanRatio : Rat := ((80918746130000000000 : Rat) / 789706878895229234941)
def q11EdgeS003G028082F01AtanDown : Rat := ((112663451025 : Rat) / 1099511627776)
def q11EdgeS003G028082F01AtanUp : Rat := ((56331725513 : Rat) / 549755813888)
def q11EdgeS003G028082F01AtanIndex : Nat := 0
theorem q11EdgeS003G028082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082F01AtanArgument = q11EdgeS003G028082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082F01AtanArgument = N3.frac (789706878895229234941) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (789706878895229234941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789706878895229234941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082F01AtanMagnitude = N3.frac (789706878895229234941) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (789706878895229234941 : Int) * 80918746130000000000 = (789706878895229234941 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082F01AtanArgument = q11EdgeS003G028082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082F01AtanMagnitude = q11EdgeS003G028082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G028082F01AtanMagnitude = N3.frac (789706878895229234941) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (789706878895229234941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708788132765229234940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (789706878895229234941 : Int) = (80918746130000000000 : Int) * 1 * (789706878895229234941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082F01AtanMagnitude) = N3.frac (80918746130000000000) (789706878895229234941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082F01AtanReduced = N3.frac (80918746130000000000) (789706878895229234941) := rfl
  have hInt14 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 789706878895229234941 = (80918746130000000000 : Int) * 789706878895229234941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082F01AtanMagnitude) = q11EdgeS003G028082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082F01AtanIndex_exact : atIdx q11EdgeS003G028082F01AtanReduced = q11EdgeS003G028082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G028082F01AtanReduced = N3.frac (80918746130000000000) (789706878895229234941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (789706878895229234941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789706878895229234940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (80918746130000000000 : Int) * 8 < (1 : Int) * 789706878895229234941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142356909855229234940 rfl
  have hBridge13 : q11EdgeS003G028082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G028082F01AtanIndex]
theorem q11EdgeS003G028082F01AtanRatio_exact : (q11EdgeS003G028082F01AtanReduced - (q11EdgeS003G028082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082F01AtanReduced * ((q11EdgeS003G028082F01AtanIndex : Rat) / 4)) = q11EdgeS003G028082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G028082F01AtanReduced = N3.frac (80918746130000000000) (789706878895229234941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G028082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G028082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G028082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 1 - (0 : Int) * 789706878895229234941) * (789706878895229234941 : Int) = (80918746130000000000 : Int) * 789706878895229234941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G028082F01AtanReduced - ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (80918746130000000000) (789706878895229234941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 789706878895229234941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G028082F01AtanReduced * ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082F01AtanReduced * ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (80918746130000000000 : Int) * 1 * (789706878895229234941 : Int) = (80918746130000000000 : Int) * 789706878895229234941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F01AtanReduced - ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F01AtanReduced * ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (80918746130000000000) (789706878895229234941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082F01AtanRatio = N3.frac (80918746130000000000) (789706878895229234941) := rfl
  have hInt35 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (789706878895229234941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (80918746130000000000 : Int) * 789706878895229234941 = (80918746130000000000 : Int) * 789706878895229234941 := rfl
  have hBridge38 : ((q11EdgeS003G028082F01AtanReduced - ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F01AtanReduced * ((q11EdgeS003G028082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082F01AtanDown_exact : rdn q11EdgeS003G028082F01AtanRatio = q11EdgeS003G028082F01AtanDown := by
  have hBridge1 : q11EdgeS003G028082F01AtanRatio = N3.frac (80918746130000000000) (789706878895229234941) := rfl
  have hInt2 : 0 < (789706878895229234941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112663451025 : Int) * 789706878895229234941 ≤ (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470935489956427735475 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 < ((112663451025 : Int)+1) * 789706878895229234941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318771388938801499465 rfl
  have hBridge5 : (rdn q11EdgeS003G028082F01AtanRatio) = N3.frac (112663451025) 1099511627776 := root129_rdn_cert (112663451025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112663451025 : Int) * 1099511627776 = (112663451025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082F01AtanRatio) = q11EdgeS003G028082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082F01AtanUp_exact : rup q11EdgeS003G028082F01AtanRatio = q11EdgeS003G028082F01AtanUp := by
  have hBridge1 : q11EdgeS003G028082F01AtanRatio = N3.frac (80918746130000000000) (789706878895229234941) := rfl
  have hInt2 : 0 < (789706878895229234941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112663451026 : Int)-1) * 789706878895229234941 < (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470935489956427735474 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 ≤ (112663451026 : Int) * 789706878895229234941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318771388938801499466 rfl
  have hBridge5 : (rup q11EdgeS003G028082F01AtanRatio) = N3.frac (112663451026) 1099511627776 := root129_rup_cert (112663451026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F01AtanUp = N3.frac (56331725513) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112663451026 : Int) * 549755813888 = (56331725513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082F01AtanRatio) = q11EdgeS003G028082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082F01AtanH0 : Rat := ((198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G028082F01AtanH1 : Rat := ((163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G028082F01AtanH2 : Rat := ((135035183936050671757651029604501454498286661051459360859417960595939250877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G028082F01AtanH3 : Rat := ((15946361150287691167699048342497675580189702727111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G028082F01AtanH4 : Rat := ((13183946536989157759812311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F01AtanP1 : Rat := ((12693053196862573550625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082F01AtanP2 : Rat := ((161113599458383198343835481225237819437890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082F01AtanP3 : Rat := ((2045023488663267054269714534181488690497497432427261458066650390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082F01AtanP4 : Rat := ((25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082F01AtanP5 : Rat := ((329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082F01AtanP6 : Rat := ((4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082F01AtanH6_exact : hsum (-q11EdgeS003G028082F01AtanDown ^ 2) 6 0 = q11EdgeS003G028082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge8 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (-12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082F01AtanH5_exact : hsum (-q11EdgeS003G028082F01AtanDown ^ 2) 5 1 = q11EdgeS003G028082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge8 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (-12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12693053196862573550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH6)) = q11EdgeS003G028082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F01AtanDown ^ 2) 5 0 q11EdgeS003G028082F01AtanH6 q11EdgeS003G028082F01AtanH5 q11EdgeS003G028082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e4a7514012a95a9f : q11EdgeS003G028082F01AtanH4 = N3.frac (13183946536989157759812311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanH4_exact : hsum (-q11EdgeS003G028082F01AtanDown ^ 2) 4 2 = q11EdgeS003G028082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge8 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (-12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F01AtanH4 = N3.frac (13183946536989157759812311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4a7514012a95a9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12693053196862573550625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12693053196862573550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH5) = N3.frac (-12693053196862573550625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12693053196862573550625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13183946536989157759812311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH5)) = N3.frac (13183946536989157759812311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13183946536989157759812311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13183946536989157759812311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH5)) = q11EdgeS003G028082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F01AtanDown ^ 2) 4 1 q11EdgeS003G028082F01AtanH5 q11EdgeS003G028082F01AtanH4 q11EdgeS003G028082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a9ec8d6965277d22 : q11EdgeS003G028082F01AtanH3 = N3.frac (15946361150287691167699048342497675580189702727111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanH3_exact : hsum (-q11EdgeS003G028082F01AtanDown ^ 2) 3 3 = q11EdgeS003G028082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge8 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (-12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F01AtanH3 = N3.frac (15946361150287691167699048342497675580189702727111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9ec8d6965277d22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F01AtanH4 = N3.frac (13183946536989157759812311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4a7514012a95a9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12693053196862573550625 : Int) * (13183946536989157759812311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18593837193177276077354973911633948003650749375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH4) = N3.frac (-18593837193177276077354973911633948003650749375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18593837193177276077354973911633948003650749375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15946361150287691167699048342497675580189702727111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH4)) = N3.frac (15946361150287691167699048342497675580189702727111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15946361150287691167699048342497675580189702727111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15946361150287691167699048342497675580189702727111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH4)) = q11EdgeS003G028082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F01AtanDown ^ 2) 3 2 q11EdgeS003G028082F01AtanH4 q11EdgeS003G028082F01AtanH3 q11EdgeS003G028082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_816bbae94cc59aeb : q11EdgeS003G028082F01AtanH2 = N3.frac (135035183936050671757651029604501454498286661051459360859417960595939250877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanH2_exact : hsum (-q11EdgeS003G028082F01AtanDown ^ 2) 2 4 = q11EdgeS003G028082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge8 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (-12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F01AtanH2 = N3.frac (135035183936050671757651029604501454498286661051459360859417960595939250877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_816bbae94cc59aeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F01AtanH3 = N3.frac (15946361150287691167699048342497675580189702727111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9ec8d6965277d22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12693053196862573550625 : Int) * (15946361150287691167699048342497675580189702727111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-202408010376984324052575590540654244085919801592659783189143380718494375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH3) = N3.frac (-202408010376984324052575590540654244085919801592659783189143380718494375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-202408010376984324052575590540654244085919801592659783189143380718494375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135035183936050671757651029604501454498286661051459360859417960595939250877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH3)) = N3.frac (135035183936050671757651029604501454498286661051459360859417960595939250877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135035183936050671757651029604501454498286661051459360859417960595939250877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135035183936050671757651029604501454498286661051459360859417960595939250877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH3)) = q11EdgeS003G028082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F01AtanDown ^ 2) 2 3 q11EdgeS003G028082F01AtanH3 q11EdgeS003G028082F01AtanH2 q11EdgeS003G028082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_190f3470166a6c5b : q11EdgeS003G028082F01AtanH1 = N3.frac (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanH1_exact : hsum (-q11EdgeS003G028082F01AtanDown ^ 2) 1 5 = q11EdgeS003G028082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge8 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (-12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F01AtanH1 = N3.frac (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_190f3470166a6c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F01AtanH2 = N3.frac (135035183936050671757651029604501454498286661051459360859417960595939250877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_816bbae94cc59aeb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12693053196862573550625 : Int) * (135035183936050671757651029604501454498286661051459360859417960595939250877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-342801754629682723367683705930404252224353577734591792804597129635298014941657262695555307029625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH2) = N3.frac (-342801754629682723367683705930404252224353577734591792804597129635298014941657262695555307029625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-342801754629682723367683705930404252224353577734591792804597129635298014941657262695555307029625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH2)) = N3.frac (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH2)) = q11EdgeS003G028082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F01AtanDown ^ 2) 1 4 q11EdgeS003G028082F01AtanH2 q11EdgeS003G028082F01AtanH1 q11EdgeS003G028082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2770d46b58c5638f : q11EdgeS003G028082F01AtanH0 = N3.frac (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanH0_exact : hsum (-q11EdgeS003G028082F01AtanDown ^ 2) 0 6 = q11EdgeS003G028082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge8 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (-12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F01AtanH0 = N3.frac (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2770d46b58c5638f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F01AtanH1 = N3.frac (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_190f3470166a6c5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12693053196862573550625 : Int) * (163442596502021028174313620257264300067735187488258487907508412413405024840284350563681414773027477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-691528524011165897638431675324509942346358510429326793694174735331009960561306087697940393036971643214253377105525174375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH1) = N3.frac (-691528524011165897638431675324509942346358510429326793694174735331009960561306087697940393036971643214253377105525174375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-691528524011165897638431675324509942346358510429326793694174735331009960561306087697940393036971643214253377105525174375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH1)) = N3.frac (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F01AtanDown ^ 2)) * q11EdgeS003G028082F01AtanH1)) = q11EdgeS003G028082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F01AtanDown ^ 2) 0 5 q11EdgeS003G028082F01AtanH1 q11EdgeS003G028082F01AtanH0 q11EdgeS003G028082F01AtanH1_exact hBridge33
theorem q11EdgeS003G028082F01AtanP0_exact : (q11EdgeS003G028082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e7f9ea73a827c27 : q11EdgeS003G028082F01AtanP1 = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanP1_exact : (q11EdgeS003G028082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G028082F01AtanP1 = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e7f9ea73a827c27
  have hBridge2 : q11EdgeS003G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge10 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12693053196862573550625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01AtanP0 * (q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12693053196862573550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12693053196862573550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F01AtanP0 * (q11EdgeS003G028082F01AtanDown ^ 2)) = q11EdgeS003G028082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01AtanDown ^ 2) 0 q11EdgeS003G028082F01AtanP0 q11EdgeS003G028082F01AtanP1 q11EdgeS003G028082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dbaea1e7ce852a02 : q11EdgeS003G028082F01AtanP2 = N3.frac (161113599458383198343835481225237819437890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanP2_exact : (q11EdgeS003G028082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G028082F01AtanP2 = N3.frac (161113599458383198343835481225237819437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbaea1e7ce852a02
  have hBridge2 : q11EdgeS003G028082F01AtanP1 = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e7f9ea73a827c27
  have hBridge3 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge10 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12693053196862573550625 : Int) * (12693053196862573550625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (161113599458383198343835481225237819437890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01AtanP1 * (q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (161113599458383198343835481225237819437890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161113599458383198343835481225237819437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (161113599458383198343835481225237819437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F01AtanP1 * (q11EdgeS003G028082F01AtanDown ^ 2)) = q11EdgeS003G028082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01AtanDown ^ 2) 1 q11EdgeS003G028082F01AtanP1 q11EdgeS003G028082F01AtanP2 q11EdgeS003G028082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a04a4f280639e6f9 : q11EdgeS003G028082F01AtanP3 = N3.frac (2045023488663267054269714534181488690497497432427261458066650390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanP3_exact : (q11EdgeS003G028082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G028082F01AtanP3 = N3.frac (2045023488663267054269714534181488690497497432427261458066650390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a04a4f280639e6f9
  have hBridge2 : q11EdgeS003G028082F01AtanP2 = N3.frac (161113599458383198343835481225237819437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbaea1e7ce852a02
  have hBridge3 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge10 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161113599458383198343835481225237819437890625 : Int) * (12693053196862573550625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2045023488663267054269714534181488690497497432427261458066650390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01AtanP2 * (q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (2045023488663267054269714534181488690497497432427261458066650390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2045023488663267054269714534181488690497497432427261458066650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2045023488663267054269714534181488690497497432427261458066650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F01AtanP2 * (q11EdgeS003G028082F01AtanDown ^ 2)) = q11EdgeS003G028082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01AtanDown ^ 2) 2 q11EdgeS003G028082F01AtanP2 q11EdgeS003G028082F01AtanP3 q11EdgeS003G028082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c287d754d7feb358 : q11EdgeS003G028082F01AtanP4 = N3.frac (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanP4_exact : (q11EdgeS003G028082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G028082F01AtanP4 = N3.frac (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c287d754d7feb358
  have hBridge2 : q11EdgeS003G028082F01AtanP3 = N3.frac (2045023488663267054269714534181488690497497432427261458066650390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a04a4f280639e6f9
  have hBridge3 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge10 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2045023488663267054269714534181488690497497432427261458066650390625 : Int) * (12693053196862573550625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01AtanP3 * (q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F01AtanP3 * (q11EdgeS003G028082F01AtanDown ^ 2)) = q11EdgeS003G028082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01AtanDown ^ 2) 3 q11EdgeS003G028082F01AtanP3 q11EdgeS003G028082F01AtanP4 q11EdgeS003G028082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fe4fe22098ef1aa : q11EdgeS003G028082F01AtanP5 = N3.frac (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanP5_exact : (q11EdgeS003G028082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G028082F01AtanP5 = N3.frac (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fe4fe22098ef1aa
  have hBridge2 : q11EdgeS003G028082F01AtanP4 = N3.frac (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c287d754d7feb358
  have hBridge3 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge10 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25957591930436334822727504212114008499111209242583353145806120649667069862841949462890625 : Int) * (12693053196862573550625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01AtanP4 * (q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F01AtanP4 * (q11EdgeS003G028082F01AtanDown ^ 2)) = q11EdgeS003G028082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01AtanDown ^ 2) 4 q11EdgeS003G028082F01AtanP4 q11EdgeS003G028082F01AtanP5 q11EdgeS003G028082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_167d4f29f32b8b3c : q11EdgeS003G028082F01AtanP6 = N3.frac (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanP6_exact : (q11EdgeS003G028082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G028082F01AtanP6 = N3.frac (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_167d4f29f32b8b3c
  have hBridge2 : q11EdgeS003G028082F01AtanP5 = N3.frac (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fe4fe22098ef1aa
  have hBridge3 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112663451025 : Int) * (112663451025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12693053196862573550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F01AtanDown ^ 2) = (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanDown) := pow_two q11EdgeS003G028082F01AtanDown
  have hBridge10 : (q11EdgeS003G028082F01AtanDown ^ 2) = N3.frac (12693053196862573550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329481095235479061633258758110228570751102521084377152856883473579114446275141744448545843156089878082275390625 : Int) * (12693053196862573550625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F01AtanP5 * (q11EdgeS003G028082F01AtanDown ^ 2)) = N3.frac (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F01AtanP5 * (q11EdgeS003G028082F01AtanDown ^ 2)) = q11EdgeS003G028082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F01AtanDown ^ 2) 5 q11EdgeS003G028082F01AtanP5 q11EdgeS003G028082F01AtanP6 q11EdgeS003G028082F01AtanP5_exact hBridge19
def q11EdgeS003G028082F01AtanSeries : QI := ⟨((350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Rat) / (1001 * 2 ^ 520)), ((350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G028082F01AtanShifted : QI := ⟨((350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Rat) / (1001 * 2 ^ 520)), ((350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G028082F01AtanPositive : QI := ⟨((481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G028082F01AtanValue : QI := ⟨((1614837210993 : Rat) / 1099511627776), ((1614837210995 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f322ad0b2c478a5e : q11EdgeS003G028082F01AtanSeries.lo = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3c34088d9051b6b : q11EdgeS003G028082F01AtanSeries.hi = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanSeries_exact : atser q11EdgeS003G028082F01AtanRatio = q11EdgeS003G028082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082F01AtanRatio q11EdgeS003G028082F01AtanDown q11EdgeS003G028082F01AtanUp q11EdgeS003G028082F01AtanH0 q11EdgeS003G028082F01AtanP6 q11EdgeS003G028082F01AtanSeries
    q11EdgeS003G028082F01AtanDown_exact q11EdgeS003G028082F01AtanUp_exact q11EdgeS003G028082F01AtanH0_exact q11EdgeS003G028082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F01AtanDown = N3.frac (112663451025) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082F01AtanUp = N3.frac (56331725513) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G028082F01AtanH0 = N3.frac (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2770d46b58c5638f
  have hBridge7 : q11EdgeS003G028082F01AtanP6 = N3.frac (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_167d4f29f32b8b3c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (112663451025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112663451025 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (112663451025 : Int) * (198141712088680795505867344568907404381040987537420883694266595718298856934735465898784751809533641377350290864796031815577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (22323329075912739261333325674985899091243281737939853084901225680002037964580050783618293492510173533407018039115452627068601171616425 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanH0) = N3.frac (22323329075912739261333325674985899091243281737939853084901225680002037964580050783618293492510173533407018039115452627068601171616425) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (112663451025 : Int) * (4182121069184479554036197004191870898835311849176808330484585430869350521419478339492409892209059924404708800153856337070465087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (471172192258686248926270922259022566714054886060333531907362105208177595643501611382451445250120951854460112185520505896424235403537750244140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanP6) = N3.frac (471172192258686248926270922259022566714054886060333531907362105208177595643501611382451445250120951854460112185520505896424235403537750244140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (471172192258686248926270922259022566714054886060333531907362105208177595643501611382451445250120951854460112185520505896424235403537750244140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (471172192258686248926270922259022566714054886060333531907362105208177595643501611382451445250120951854460112185520505896424235403537750244140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanP6) / (13 : Rat)) = N3.frac (471172192258686248926270922259022566714054886060333531907362105208177595643501611382451445250120951854460112185520505896424235403537750244140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((22323329075912739261333325674985899091243281737939853084901225680002037964580050783618293492510173533407018039115452627068601171616425 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (471172192258686248926270922259022566714054886060333531907362105208177595643501611382451445250120951854460112185520505896424235403537750244140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanH0) - ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanP6) / (13 : Rat))) = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((22323329075912739261333325674985899091243281737939853084901225680002037964580050783618293492510173533407018039115452627068601171616425 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (471172192258686248926270922259022566714054886060333531907362105208177595643501611382451445250120951854460112185520505896424235403537750244140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (350834235695159860797429096901477595767049942835805490786339163084593587309904266333018695205626866758390857396422542972242459431325801876472863972923355858525 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanH0) + ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanP6) / (13 : Rat))) = N3.frac (350834235695159860797429096901477595767049942835805490786339163084593587309904266333018695205626866758390857396422542972242459431325801876472863972923355858525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56331725513 : Int) * 1099511627776 - (112663451025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G028082F01AtanUp - q11EdgeS003G028082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((350834235695159860797429096901477595767049942835805490786339163084593587309904266333018695205626866758390857396422542972242459431325801876472863972923355858525 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanH0) + ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F01AtanUp - q11EdgeS003G028082F01AtanDown)) = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082F01AtanSeries.lo = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f322ad0b2c478a5e
  have hBridge52 : q11EdgeS003G028082F01AtanSeries.hi = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3c34088d9051b6b
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanH0) - ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanP6) / (13 : Rat))) = q11EdgeS003G028082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanH0) + ((q11EdgeS003G028082F01AtanDown * q11EdgeS003G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F01AtanUp - q11EdgeS003G028082F01AtanDown)) = q11EdgeS003G028082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_940fa203379a9322 : q11EdgeS003G028082F01AtanShifted.lo = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f436039ca88fb605 : q11EdgeS003G028082F01AtanShifted.hi = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanShifted_exact : atanS q11EdgeS003G028082F01AtanReduced = q11EdgeS003G028082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082F01AtanReduced q11EdgeS003G028082F01AtanRatio q11EdgeS003G028082F01AtanIndex q11EdgeS003G028082F01AtanSeries q11EdgeS003G028082F01AtanShifted
    q11EdgeS003G028082F01AtanIndex_exact q11EdgeS003G028082F01AtanRatio_exact q11EdgeS003G028082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F01AtanSeries.lo = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f322ad0b2c478a5e
  have hBridge5 : q11EdgeS003G028082F01AtanSeries.hi = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3c34088d9051b6b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G028082F01AtanSeries.lo) = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G028082F01AtanSeries.hi) = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G028082F01AtanShifted.lo = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_940fa203379a9322
  have hBridge17 : q11EdgeS003G028082F01AtanShifted.hi = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f436039ca88fb605
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G028082F01AtanSeries.lo) = q11EdgeS003G028082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G028082F01AtanSeries.hi) = q11EdgeS003G028082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G028082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5dd97d687d5913ea : q11EdgeS003G028082F01AtanPositive.lo = N3.frac (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_090a0320161faffb : q11EdgeS003G028082F01AtanPositive.hi = N3.frac (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F01AtanPositive_exact : atanP q11EdgeS003G028082F01AtanMagnitude = q11EdgeS003G028082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082F01AtanMagnitude q11EdgeS003G028082F01AtanReduced q11EdgeS003G028082F01AtanShifted q11EdgeS003G028082F01AtanPositive
    q11EdgeS003G028082F01AtanReduced_exact q11EdgeS003G028082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F01AtanMagnitude = N3.frac (789706878895229234941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (789706878895229234941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708788132765229234940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082F01AtanShifted.lo = N3.frac (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_940fa203379a9322
  have hBridge24 : q11EdgeS003G028082F01AtanShifted.hi = N3.frac (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f436039ca88fb605
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (350834235698284731096295405125090574594072902307859837527146799206603603426489263443577280591367293167557412859553529730294987460844145300127831546514952324701 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F01AtanShifted.hi) = N3.frac (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (350834235695087300279821259219142950045022053360531526333885871720679853545702206983289595957473969235822338769836956114965889273417752544220719159385758202275 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F01AtanShifted.lo) = N3.frac (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082F01AtanPositive.lo = N3.frac (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dd97d687d5913ea
  have hBridge46 : q11EdgeS003G028082F01AtanPositive.hi = N3.frac (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_090a0320161faffb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F01AtanShifted.hi) = q11EdgeS003G028082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F01AtanShifted.lo) = q11EdgeS003G028082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082F01AtanValue_exact : atanI q11EdgeS003G028082F01AtanArgument = q11EdgeS003G028082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082F01AtanArgument q11EdgeS003G028082F01AtanMagnitude q11EdgeS003G028082F01AtanPositive q11EdgeS003G028082F01AtanValue
    q11EdgeS003G028082F01AtanMagnitude_exact q11EdgeS003G028082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F01AtanArgument = N3.frac (789706878895229234941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (789706878895229234941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789706878895229234941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F01AtanPositive.lo = N3.frac (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dd97d687d5913ea
  have hBridge10 : q11EdgeS003G028082F01AtanPositive.hi = N3.frac (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_090a0320161faffb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1614837210993 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170587044547176827053965610702027019133077150946757261048155425523132582121519175977962274742130162305563869870923186353710864263404422269509800216950634488901416527748661248 rfl
  have hInt13 : (481239017308975065844006140579004933393264534884900295543492182510023116846024747098067046855379830682934343160619394991937702311539234327168443528216274223519311336793999923 : Int) * 1099511627776 < ((1614837210993 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157079355303226974134354677950415656003808717862153524379122040423290410898588746965853061499692843825239887210245576754311783116838705575128385394745903111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G028082F01AtanPositive.lo) = N3.frac (1614837210993) 1099511627776 := root129_rdn_cert (1614837210993 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1614837210995 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 178195568079657510948234789641478261053031542207750231736963574969868971865452940601943285280354751760622601519315201961231704332299511998129717812429643967319828135344603135 rfl
  have hInt17 : (481239017309279996610460198468030094693999346257373964378128650379260289131848254527847959869824750097661723874127225005132719382946893247756461007359272444303209357137638861 : Int) * 1099511627776 ≤ (1614837210995 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149470831770746290240085499010964414083854326601160553690313890976554021154654982341872050961468254370181155561853561146790943047943615846508467799266893632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G028082F01AtanPositive.hi) = N3.frac (1614837210995) 1099511627776 := root129_rup_cert (1614837210995 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082F01AtanValue.lo = N3.frac (1614837210993) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082F01AtanValue.hi = N3.frac (1614837210995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614837210993 : Int) * 1099511627776 = (1614837210993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082F01AtanPositive.lo) = q11EdgeS003G028082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614837210995 : Int) * 1099511627776 = (1614837210995 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082F01AtanPositive.hi) = q11EdgeS003G028082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082F01 : EV := ⟨⟨((2097949677799 : Rat) / 1099511627776), ((2097949677805 : Rat) / 1099511627776)⟩, ⟨((2963906939867 : Rat) / 2199023255552), ((2963906939869 : Rat) / 2199023255552)⟩, ⟨((1614837210993 : Rat) / 1099511627776), ((1614837210995 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082F01AtU_exact : edge q11EdgeS003G028082F01U q11EdgeS003G028082Y = q11EdgeS003G028082F01 := by
  refine q11Edge082_exact q11EdgeS003G028082F01U q11EdgeS003G028082Y q11EdgeS003G028082F01LogArgument q11EdgeS003G028082F01AtanArgument q11EdgeS003G028082F01LogValue q11EdgeS003G028082F01AtanValue q11EdgeS003G028082F01
    q11EdgeS003G028082F01LogArgument_exact q11EdgeS003G028082F01AtanArgument_exact q11EdgeS003G028082F01LogValue_exact q11EdgeS003G028082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F01U = N3.frac (789706878895229234941) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (789706878895229234941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789706878895229234941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082F01LogValue.lo = N3.frac (2963906939867) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082F01LogValue.hi = N3.frac (2963906939869) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2963906939867 : Int) * (2199023255552 : Int) = (2963906939867 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.lo) = N3.frac (2963906939867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2963906939869 : Int) * (2199023255552 : Int) = (2963906939869 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.hi) = N3.frac (2963906939869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082F01AtanValue.lo = N3.frac (1614837210993) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082F01AtanValue.hi = N3.frac (1614837210995) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2963906939867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (764883684315 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.lo) - (1 : Rat)) = N3.frac (764883684315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (789706878895229234941 : Int) * (764883684315 : Int) * (90706655909193562504264941568000 : Int) = (120806781411656490819634162330083 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.lo) - (1 : Rat))) = N3.frac (120806781411656490819634162330083) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (1614837210993 : Int) * (354322874645287353532284928 : Int) = (204172816121280956573578125 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.lo) = N3.frac (204172816121280956573578125) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((120806781411656490819634162330083 : Int) * 354322874645287353532284928 + (204172816121280956573578125 : Int) * 90706655909193562504264941568000) * (90706655909193562504264941568000 : Int) = (173075022338704415702470162330083 : Int) * 90706655909193562504264941568000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.lo)) = N3.frac (173075022338704415702470162330083) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2963906939869 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (764883684317 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.hi) - (1 : Rat)) = N3.frac (764883684317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (789706878895229234941 : Int) * (764883684317 : Int) * (453533279545967812521324707840000 : Int) = (604033907059861867855961270120297 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.hi) - (1 : Rat))) = N3.frac (604033907059861867855961270120297) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (1614837210995 : Int) * (354322874645287353532284928 : Int) = (204172816121533827655234375 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.hi) = N3.frac (204172816121533827655234375) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((604033907059861867855961270120297 : Int) * 354322874645287353532284928 + (204172816121533827655234375 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (865375111695425167254661270120297 : Int) * 453533279545967812521324707840000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.hi)) = N3.frac (865375111695425167254661270120297) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90706655909193562504264941568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2097949677799 : Int) * 90706655909193562504264941568000 ≤ (173075022338704415702470162330083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79060658194340961703354494353408 rfl
  have hInt80 : (173075022338704415702470162330083 : Int) * 1099511627776 < ((2097949677799 : Int)+1) * 90706655909193562504264941568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11645997714852600800910447214591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.lo))) = N3.frac (2097949677799) 1099511627776 := root129_rdn_cert (2097949677799 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2097949677805 : Int)-1) * 453533279545967812521324707840000 < (865375111695425167254661270120297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220105094101818541278953023209471 rfl
  have hInt84 : (865375111695425167254661270120297 : Int) * 1099511627776 ≤ (2097949677805 : Int) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233428185444149271242371684630528 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.hi))) = N3.frac (2097949677805) 1099511627776 := root129_rup_cert (2097949677805 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082F01.g.lo = N3.frac (2097949677799) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2097949677799 : Int) * 1099511627776 = (2097949677799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.lo))) = q11EdgeS003G028082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082F01.g.hi = N3.frac (2097949677805) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2097949677805 : Int) * 1099511627776 = (2097949677805 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F01AtanValue.hi))) = q11EdgeS003G028082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082F01.l.lo = N3.frac (2963906939867) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2963906939867 : Int) * 2199023255552 = (2963906939867 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.lo) = q11EdgeS003G028082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082F01.l.hi = N3.frac (2963906939869) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2963906939869 : Int) * 2199023255552 = (2963906939869 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F01LogValue.hi) = q11EdgeS003G028082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082F01.a.lo = N3.frac (1614837210993) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1614837210993 : Int) * 1099511627776 = (1614837210993 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082F01AtanValue.lo = q11EdgeS003G028082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082F01.a.hi = N3.frac (1614837210995) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1614837210995 : Int) * 1099511627776 = (1614837210995 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082F01AtanValue.hi = q11EdgeS003G028082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082F01_exact : edge (q11EdgeS003G028082X + frequencyEdge 1) q11EdgeS003G028082Y = q11EdgeS003G028082F01 := by
  rw [q11EdgeS003G028082F01U_exact]
  exact q11EdgeS003G028082F01AtU_exact

end Li2Lean.P0.Q11Data
end
