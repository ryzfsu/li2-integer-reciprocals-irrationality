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
def q11EdgeS003G028082F03U : Rat := ((1202192993719987324941 : Rat) / 206243057412379045000)
def q11EdgeS003G028082F03LogArgument : Rat := ((1451815837624676873681050424901697120653481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082F03AtanArgument : Rat := ((1202192993719987324941 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082F03U_exact : q11EdgeS003G028082X + frequencyEdge 3 = q11EdgeS003G028082F03U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 2 + (7 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (1202192993719987324941 : Int) * 206243057412379045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G028082X + frequencyEdge 3) = N3.frac (1202192993719987324941) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082F03U = N3.frac (1202192993719987324941) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1202192993719987324941 : Int) * 206243057412379045000 = (1202192993719987324941 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X + frequencyEdge 3) = q11EdgeS003G028082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082F03LogArgument_exact : q11EdgeS003G028082F03U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082F03LogArgument := by
  have hBridge1 : q11EdgeS003G028082F03U = N3.frac (1202192993719987324941) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1202192993719987324941 : Int) * (1202192993719987324941 : Int) * (42536198730805878937137606755112025000000 : Int) = (1445267994149425483704150424901697120653481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082F03U * q11EdgeS003G028082F03U) = N3.frac (1445267994149425483704150424901697120653481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03U ^ 2) = (q11EdgeS003G028082F03U * q11EdgeS003G028082F03U) := pow_two q11EdgeS003G028082F03U
  have hBridge8 : (q11EdgeS003G028082F03U ^ 2) = N3.frac (1445267994149425483704150424901697120653481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1445267994149425483704150424901697120653481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (1451815837624676873681050424901697120653481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082F03U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (1451815837624676873681050424901697120653481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082F03LogArgument = N3.frac (1451815837624676873681050424901697120653481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1451815837624676873681050424901697120653481 : Int) * 42536198730805878937137606755112025000000 = (1451815837624676873681050424901697120653481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082F03U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082F03AtanArgument_exact : q11EdgeS003G028082F03U / q11EdgeS003G028082Y = q11EdgeS003G028082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G028082F03U = N3.frac (1202192993719987324941) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1202192993719987324941 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (1202192993719987324941 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082F03U / q11EdgeS003G028082Y) = N3.frac (1202192993719987324941) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082F03AtanArgument = N3.frac (1202192993719987324941) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1202192993719987324941 : Int) * 80918746130000000000 = (1202192993719987324941 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082F03U / q11EdgeS003G028082Y) = q11EdgeS003G028082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082F03LogK : Int := 5
def q11EdgeS003G028082F03LogDown : Rat := ((73296412567 : Rat) / 68719476736)
def q11EdgeS003G028082F03LogUp : Rat := ((1172742601073 : Rat) / 1099511627776)
def q11EdgeS003G028082F03LogY : Rat := ((4576935831 : Rat) / 142015889303)
theorem q11EdgeS003G028082F03LogK_exact : logRed q11EdgeS003G028082F03LogArgument = q11EdgeS003G028082F03LogK := by
  have hBridge1 : q11EdgeS003G028082F03LogArgument = N3.frac (1451815837624676873681050424901697120653481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11921519410255297302300176301715823375079 : Int) * 1451815837624676873681050424901697120653481 + (406896977275588551581361660671646713262058 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082F03LogArgument.num = (1451815837624676873681050424901697120653481 : Int) ∧ q11EdgeS003G028082F03LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (-11921519410255297302300176301715823375079) (406896977275588551581361660671646713262058) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1451815837624676873681050424901697120653481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1451815837624676873681050424901697120653481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1451815837624676873681050424901697120653481 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2722316718771576251976806832327169600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1451815837624676873681050424901697120653481 : Int) * 1 * (2722316718771576251976806832327169600000000 : Int) = (1451815837624676873681050424901697120653481 : Int) * 42536198730805878937137606755112025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082F03LogArgument / pow2z (6 : Int)) = N3.frac (1451815837624676873681050424901697120653481) (2722316718771576251976806832327169600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2722316718771576251976806832327169600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2722316718771576251976806832327169599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1451815837624676873681050424901697120653481 : Int) * 3 ≤ (4 : Int) * 2722316718771576251976806832327169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6533819362212274386864076054603587038039557 rfl
  have hBridge42 : (q11EdgeS003G028082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2722316718771576251976806832327169600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2722316718771576251976806832327169599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1451815837624676873681050424901697120653481 : Int) * 3 < (2 : Int) * 2722316718771576251976806832327169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089185924669121882910462389949247838039556 rfl
  have hBridge46 : (q11EdgeS003G028082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS003G028082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1451815837624676873681050424901697120653481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G028082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS003G028082F03LogDown_exact : rdn (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK) = q11EdgeS003G028082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogArgument = N3.frac (1451815837624676873681050424901697120653481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1361158359385788125988403416163584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1451815837624676873681050424901697120653481 : Int) * 1 * (1361158359385788125988403416163584800000000 : Int) = (1451815837624676873681050424901697120653481 : Int) * 42536198730805878937137606755112025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK) = N3.frac (1451815837624676873681050424901697120653481) (1361158359385788125988403416163584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1361158359385788125988403416163584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1172742601072 : Int) * 1361158359385788125988403416163584800000000 ≤ (1451815837624676873681050424901697120653481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 700043544741822549068520114798257550688256 rfl
  have hInt18 : (1451815837624676873681050424901697120653481 : Int) * 1099511627776 < ((1172742601072 : Int)+1) * 1361158359385788125988403416163584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661114814643965576919883301365327249311743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK)) = N3.frac (1172742601072) 1099511627776 := root129_rdn_cert (1172742601072 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F03LogDown = N3.frac (73296412567) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1172742601072 : Int) * 68719476736 = (73296412567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK)) = q11EdgeS003G028082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F03LogUp_exact : rup (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK) = q11EdgeS003G028082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogArgument = N3.frac (1451815837624676873681050424901697120653481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1361158359385788125988403416163584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1451815837624676873681050424901697120653481 : Int) * 1 * (1361158359385788125988403416163584800000000 : Int) = (1451815837624676873681050424901697120653481 : Int) * 42536198730805878937137606755112025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK) = N3.frac (1451815837624676873681050424901697120653481) (1361158359385788125988403416163584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1361158359385788125988403416163584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1172742601073 : Int)-1) * 1361158359385788125988403416163584800000000 < (1451815837624676873681050424901697120653481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700043544741822549068520114798257550688255 rfl
  have hInt18 : (1451815837624676873681050424901697120653481 : Int) * 1099511627776 ≤ (1172742601073 : Int) * 1361158359385788125988403416163584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661114814643965576919883301365327249311744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK)) = N3.frac (1172742601073) 1099511627776 := root129_rup_cert (1172742601073 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F03LogUp = N3.frac (1172742601073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1172742601073 : Int) * 1099511627776 = (1172742601073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082F03LogArgument / pow2z q11EdgeS003G028082F03LogK)) = q11EdgeS003G028082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F03LogY_exact : logCoordinate q11EdgeS003G028082F03LogDown = q11EdgeS003G028082F03LogY := by
  have hBridge1 : q11EdgeS003G028082F03LogDown = N3.frac (73296412567) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((73296412567 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (4576935831 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082F03LogDown - (1 : Rat)) = N3.frac (4576935831) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((73296412567 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (142015889303 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082F03LogDown + (1 : Rat)) = N3.frac (142015889303) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4576935831 : Int) * 68719476736 * (142015889303 : Int) = (4576935831 : Int) * 68719476736 * (142015889303 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082F03LogDown - (1 : Rat)) / (q11EdgeS003G028082F03LogDown + (1 : Rat))) = N3.frac (4576935831) (142015889303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082F03LogDown = ((q11EdgeS003G028082F03LogDown - (1 : Rat)) / (q11EdgeS003G028082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082F03LogDown = N3.frac (4576935831) (142015889303) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt23 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4576935831 : Int) * 142015889303 = (4576935831 : Int) * 142015889303 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082F03LogDown = q11EdgeS003G028082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082F03LogH0 : Rat := ((1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428 : Rat) / 1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865)
def q11EdgeS003G028082F03LogH1 : Rat := ((63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249 : Rat) / 191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955)
def q11EdgeS003G028082F03LogH2 : Rat := ((632171185972861140613844870979141090372093487647668590180189456512608 : Rat) / 3158510723341640466246827045709945663585380169723391611400321000799665)
def q11EdgeS003G028082F03LogH3 : Rat := ((4478075768141996223254349160778140401956486935 : Rat) / 31321206004514279861427435434935981499072845037)
def q11EdgeS003G028082F03LogH4 : Rat := ((222042176034151273028948 : Rat) / 1996682768637673032755091)
def q11EdgeS003G028082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F03LogP1 : Rat := ((20948341601091660561 : Rat) / 20168512814521949825809)
def q11EdgeS003G028082F03LogP2 : Rat := ((438833015836027516687342997980442834721 : Rat) / 406768909149536102096460200453714045442504481)
def q11EdgeS003G028082F03LogP3 : Rat := ((9192823921570370702819041200940768339782600785579957138481 : Rat) / 8203923956731533678563187131714144580741247194086731458182651950129)
def q11EdgeS003G028082F03LogP4 : Rat := ((192574415787743177240681088944198855347131903886335408841883749829750123147841 : Rat) / 165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361)
def q11EdgeS003G028082F03LogP5 : Rat := ((4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801 : Rat) / 3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049)
def q11EdgeS003G028082F03LogP6 : Rat := ((84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361 : Rat) / 67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641)
theorem q11EdgeS003G028082F03LogH6_exact : hsum (q11EdgeS003G028082F03LogY ^ 2) 6 0 = q11EdgeS003G028082F03LogH6 := by
  have hBridge1 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt2 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge6 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge8 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082F03LogH5_exact : hsum (q11EdgeS003G028082F03LogY ^ 2) 5 1 = q11EdgeS003G028082F03LogH5 := by
  have hBridge1 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt2 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge6 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge8 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20948341601091660561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20168512814521949825809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH6)) = q11EdgeS003G028082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 5 0 q11EdgeS003G028082F03LogH6 q11EdgeS003G028082F03LogH5 q11EdgeS003G028082F03LogH6_exact hBridge32
theorem q11EdgeS003G028082F03LogH4_exact : hsum (q11EdgeS003G028082F03LogY ^ 2) 4 2 = q11EdgeS003G028082F03LogH4 := by
  have hBridge1 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt2 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge6 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge8 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogH4 = N3.frac (222042176034151273028948) (1996682768637673032755091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221853640959741448083899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20948341601091660561 : Int) * (1 : Int) * (221853640959741448083899 : Int) = (20948341601091660561 : Int) * 20168512814521949825809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH5) = N3.frac (20948341601091660561) (221853640959741448083899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221853640959741448083899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1996682768637673032755091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221853640959741448083899 + (20948341601091660561 : Int) * 9) * (1996682768637673032755091 : Int) = (222042176034151273028948 : Int) * 9 * 221853640959741448083899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH5)) = N3.frac (222042176034151273028948) (1996682768637673032755091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1996682768637673032755091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1996682768637673032755091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222042176034151273028948 : Int) * 1996682768637673032755091 = (222042176034151273028948 : Int) * 1996682768637673032755091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH5)) = q11EdgeS003G028082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 4 1 q11EdgeS003G028082F03LogH5 q11EdgeS003G028082F03LogH4 q11EdgeS003G028082F03LogH5_exact hBridge32
theorem q11EdgeS003G028082F03LogH3_exact : hsum (q11EdgeS003G028082F03LogY ^ 2) 3 3 = q11EdgeS003G028082F03LogH3 := by
  have hBridge1 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt2 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge6 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge8 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogH3 = N3.frac (4478075768141996223254349160778140401956486935) (31321206004514279861427435434935981499072845037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F03LogH4 = N3.frac (222042176034151273028948) (1996682768637673032755091) := rfl
  have hInt19 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1996682768637673032755091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4474458000644897123061062204990854499867549291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20948341601091660561 : Int) * (222042176034151273028948 : Int) * (4474458000644897123061062204990854499867549291 : Int) = (516823928157014313326707969612271726991092 : Int) * 20168512814521949825809 * 1996682768637673032755091 := rfl
  have hBridge23 : ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH4) = N3.frac (516823928157014313326707969612271726991092) (4474458000644897123061062204990854499867549291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4474458000644897123061062204990854499867549291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31321206004514279861427435434935981499072845037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4474458000644897123061062204990854499867549291 + (516823928157014313326707969612271726991092 : Int) * 7) * (31321206004514279861427435434935981499072845037 : Int) = (4478075768141996223254349160778140401956486935 : Int) * 7 * 4474458000644897123061062204990854499867549291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH4)) = N3.frac (4478075768141996223254349160778140401956486935) (31321206004514279861427435434935981499072845037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31321206004514279861427435434935981499072845037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31321206004514279861427435434935981499072845037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4478075768141996223254349160778140401956486935 : Int) * 31321206004514279861427435434935981499072845037 = (4478075768141996223254349160778140401956486935 : Int) * 31321206004514279861427435434935981499072845037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH4)) = q11EdgeS003G028082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 3 2 q11EdgeS003G028082F03LogH4 q11EdgeS003G028082F03LogH3 q11EdgeS003G028082F03LogH4_exact hBridge32
theorem q11EdgeS003G028082F03LogH2_exact : hsum (q11EdgeS003G028082F03LogY ^ 2) 2 4 = q11EdgeS003G028082F03LogH2 := by
  have hBridge1 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt2 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge6 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge8 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogH2 = N3.frac (632171185972861140613844870979141090372093487647668590180189456512608) (3158510723341640466246827045709945663585380169723391611400321000799665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F03LogH3 = N3.frac (4478075768141996223254349160778140401956486935) (31321206004514279861427435434935981499072845037) := rfl
  have hInt19 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31321206004514279861427435434935981499072845037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (631702144668328093249365409141989132717076033944678322280064200159933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20948341601091660561 : Int) * (4478075768141996223254349160778140401956486935 : Int) * (631702144668328093249365409141989132717076033944678322280064200159933 : Int) = (93808260906609472895892367430391531003490740598053580025051270535 : Int) * 20168512814521949825809 * 31321206004514279861427435434935981499072845037 := rfl
  have hBridge23 : ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH3) = N3.frac (93808260906609472895892367430391531003490740598053580025051270535) (631702144668328093249365409141989132717076033944678322280064200159933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631702144668328093249365409141989132717076033944678322280064200159933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3158510723341640466246827045709945663585380169723391611400321000799665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 631702144668328093249365409141989132717076033944678322280064200159933 + (93808260906609472895892367430391531003490740598053580025051270535 : Int) * 5) * (3158510723341640466246827045709945663585380169723391611400321000799665 : Int) = (632171185972861140613844870979141090372093487647668590180189456512608 : Int) * 5 * 631702144668328093249365409141989132717076033944678322280064200159933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH3)) = N3.frac (632171185972861140613844870979141090372093487647668590180189456512608) (3158510723341640466246827045709945663585380169723391611400321000799665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3158510723341640466246827045709945663585380169723391611400321000799665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3158510723341640466246827045709945663585380169723391611400321000799665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (632171185972861140613844870979141090372093487647668590180189456512608 : Int) * 3158510723341640466246827045709945663585380169723391611400321000799665 = (632171185972861140613844870979141090372093487647668590180189456512608 : Int) * 3158510723341640466246827045709945663585380169723391611400321000799665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH3)) = q11EdgeS003G028082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 2 3 q11EdgeS003G028082F03LogH3 q11EdgeS003G028082F03LogH2 q11EdgeS003G028082F03LogH3_exact hBridge32
theorem q11EdgeS003G028082F03LogH1_exact : hsum (q11EdgeS003G028082F03LogY ^ 2) 1 5 = q11EdgeS003G028082F03LogH1 := by
  have hBridge1 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt2 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge6 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge8 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogH1 = N3.frac (63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249) (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F03LogH2 = N3.frac (632171185972861140613844870979141090372093487647668590180189456512608) (3158510723341640466246827045709945663585380169723391611400321000799665) := rfl
  have hInt19 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3158510723341640466246827045709945663585380169723391611400321000799665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63702463998520868765144093589996639763772729355974962644053649695624437164341379696455553985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20948341601091660561 : Int) * (632171185972861140613844870979141090372093487647668590180189456512608 : Int) * (63702463998520868765144093589996639763772729355974962644053649695624437164341379696455553985 : Int) = (13242937954126739854471624970216583811931147268392493346154914751242641804075638752853088 : Int) * 20168512814521949825809 * 3158510723341640466246827045709945663585380169723391611400321000799665 := rfl
  have hBridge23 : ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH2) = N3.frac (13242937954126739854471624970216583811931147268392493346154914751242641804075638752853088) (63702463998520868765144093589996639763772729355974962644053649695624437164341379696455553985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63702463998520868765144093589996639763772729355974962644053649695624437164341379696455553985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63702463998520868765144093589996639763772729355974962644053649695624437164341379696455553985 + (13242937954126739854471624970216583811931147268392493346154914751242641804075638752853088 : Int) * 3) * (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 : Int) = (63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249 : Int) * 3 * 63702463998520868765144093589996639763772729355974962644053649695624437164341379696455553985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH2)) = N3.frac (63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249) (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249 : Int) * 191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 = (63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249 : Int) * 191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH2)) = q11EdgeS003G028082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 1 4 q11EdgeS003G028082F03LogH2 q11EdgeS003G028082F03LogH1 q11EdgeS003G028082F03LogH2_exact hBridge32
theorem q11EdgeS003G028082F03LogH0_exact : hsum (q11EdgeS003G028082F03LogY ^ 2) 0 6 = q11EdgeS003G028082F03LogH0 := by
  have hBridge1 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt2 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge6 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge8 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F03LogH0 = N3.frac (1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428) (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F03LogH1 = N3.frac (63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249) (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955) := rfl
  have hInt19 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20948341601091660561 : Int) * (63742192812383248984707508464907289515208522797780140124092114439878165089753606612714113249 : Int) * (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) = (445097743145484615938147509580472664068799823761482683681584653491795157315488936542895061675915552334006957563 : Int) * 20168512814521949825809 * 191107391995562606295432280769989919291318188067924887932160949086873311493024139089366661955 := rfl
  have hBridge23 : ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH1) = N3.frac (445097743145484615938147509580472664068799823761482683681584653491795157315488936542895061675915552334006957563) (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 + (445097743145484615938147509580472664068799823761482683681584653491795157315488936542895061675915552334006957563 : Int) * 1) * (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) = (1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428 : Int) * 1 * 1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH1)) = N3.frac (1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428) (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428 : Int) * 1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 = (1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428 : Int) * 1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F03LogY ^ 2) * q11EdgeS003G028082F03LogH1)) = q11EdgeS003G028082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 0 5 q11EdgeS003G028082F03LogH1 q11EdgeS003G028082F03LogH0 q11EdgeS003G028082F03LogH1_exact hBridge32
theorem q11EdgeS003G028082F03LogP0_exact : (q11EdgeS003G028082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F03LogP0 := by
  have hBridge1 : q11EdgeS003G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082F03LogP1_exact : (q11EdgeS003G028082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F03LogP1 := by
  have hBridge1 : q11EdgeS003G028082F03LogP1 = N3.frac (20948341601091660561) (20168512814521949825809) := rfl
  have hBridge2 : q11EdgeS003G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt4 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge8 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge10 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20948341601091660561 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 1 * 20168512814521949825809 := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogP0 * (q11EdgeS003G028082F03LogY ^ 2)) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20948341601091660561 : Int) * 20168512814521949825809 = (20948341601091660561 : Int) * 20168512814521949825809 := rfl
  have hBridge19 : (q11EdgeS003G028082F03LogP0 * (q11EdgeS003G028082F03LogY ^ 2)) = q11EdgeS003G028082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 0 q11EdgeS003G028082F03LogP0 q11EdgeS003G028082F03LogP1 q11EdgeS003G028082F03LogP0_exact hBridge19
theorem q11EdgeS003G028082F03LogP2_exact : (q11EdgeS003G028082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F03LogP2 := by
  have hBridge1 : q11EdgeS003G028082F03LogP2 = N3.frac (438833015836027516687342997980442834721) (406768909149536102096460200453714045442504481) := rfl
  have hBridge2 : q11EdgeS003G028082F03LogP1 = N3.frac (20948341601091660561) (20168512814521949825809) := rfl
  have hBridge3 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt4 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge8 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge10 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge9.trans hBridge8
  have hInt11 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (406768909149536102096460200453714045442504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20948341601091660561 : Int) * (20948341601091660561 : Int) * (406768909149536102096460200453714045442504481 : Int) = (438833015836027516687342997980442834721 : Int) * 20168512814521949825809 * 20168512814521949825809 := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogP1 * (q11EdgeS003G028082F03LogY ^ 2)) = N3.frac (438833015836027516687342997980442834721) (406768909149536102096460200453714045442504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (406768909149536102096460200453714045442504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (406768909149536102096460200453714045442504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (438833015836027516687342997980442834721 : Int) * 406768909149536102096460200453714045442504481 = (438833015836027516687342997980442834721 : Int) * 406768909149536102096460200453714045442504481 := rfl
  have hBridge19 : (q11EdgeS003G028082F03LogP1 * (q11EdgeS003G028082F03LogY ^ 2)) = q11EdgeS003G028082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 1 q11EdgeS003G028082F03LogP1 q11EdgeS003G028082F03LogP2 q11EdgeS003G028082F03LogP1_exact hBridge19
theorem q11EdgeS003G028082F03LogP3_exact : (q11EdgeS003G028082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F03LogP3 := by
  have hBridge1 : q11EdgeS003G028082F03LogP3 = N3.frac (9192823921570370702819041200940768339782600785579957138481) (8203923956731533678563187131714144580741247194086731458182651950129) := rfl
  have hBridge2 : q11EdgeS003G028082F03LogP2 = N3.frac (438833015836027516687342997980442834721) (406768909149536102096460200453714045442504481) := rfl
  have hBridge3 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt4 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge8 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge10 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge9.trans hBridge8
  have hInt11 : (406768909149536102096460200453714045442504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8203923956731533678563187131714144580741247194086731458182651950129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438833015836027516687342997980442834721 : Int) * (20948341601091660561 : Int) * (8203923956731533678563187131714144580741247194086731458182651950129 : Int) = (9192823921570370702819041200940768339782600785579957138481 : Int) * 406768909149536102096460200453714045442504481 * 20168512814521949825809 := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogP2 * (q11EdgeS003G028082F03LogY ^ 2)) = N3.frac (9192823921570370702819041200940768339782600785579957138481) (8203923956731533678563187131714144580741247194086731458182651950129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8203923956731533678563187131714144580741247194086731458182651950129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8203923956731533678563187131714144580741247194086731458182651950129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9192823921570370702819041200940768339782600785579957138481 : Int) * 8203923956731533678563187131714144580741247194086731458182651950129 = (9192823921570370702819041200940768339782600785579957138481 : Int) * 8203923956731533678563187131714144580741247194086731458182651950129 := rfl
  have hBridge19 : (q11EdgeS003G028082F03LogP2 * (q11EdgeS003G028082F03LogY ^ 2)) = q11EdgeS003G028082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 2 q11EdgeS003G028082F03LogP2 q11EdgeS003G028082F03LogP3 q11EdgeS003G028082F03LogP2_exact hBridge19
theorem q11EdgeS003G028082F03LogP4_exact : (q11EdgeS003G028082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F03LogP4 := by
  have hBridge1 : q11EdgeS003G028082F03LogP4 = N3.frac (192574415787743177240681088944198855347131903886335408841883749829750123147841) (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361) := rfl
  have hBridge2 : q11EdgeS003G028082F03LogP3 = N3.frac (9192823921570370702819041200940768339782600785579957138481) (8203923956731533678563187131714144580741247194086731458182651950129) := rfl
  have hBridge3 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt4 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge8 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge10 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge9.trans hBridge8
  have hInt11 : (8203923956731533678563187131714144580741247194086731458182651950129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9192823921570370702819041200940768339782600785579957138481 : Int) * (20948341601091660561 : Int) * (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 : Int) = (192574415787743177240681088944198855347131903886335408841883749829750123147841 : Int) * 8203923956731533678563187131714144580741247194086731458182651950129 * 20168512814521949825809 := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogP3 * (q11EdgeS003G028082F03LogY ^ 2)) = N3.frac (192574415787743177240681088944198855347131903886335408841883749829750123147841) (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (192574415787743177240681088944198855347131903886335408841883749829750123147841 : Int) * 165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 = (192574415787743177240681088944198855347131903886335408841883749829750123147841 : Int) * 165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 := rfl
  have hBridge19 : (q11EdgeS003G028082F03LogP3 * (q11EdgeS003G028082F03LogY ^ 2)) = q11EdgeS003G028082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 3 q11EdgeS003G028082F03LogP3 q11EdgeS003G028082F03LogP4 q11EdgeS003G028082F03LogP3_exact hBridge19
theorem q11EdgeS003G028082F03LogP5_exact : (q11EdgeS003G028082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F03LogP5 := by
  have hBridge1 : q11EdgeS003G028082F03LogP5 = N3.frac (4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801) (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049) := rfl
  have hBridge2 : q11EdgeS003G028082F03LogP4 = N3.frac (192574415787743177240681088944198855347131903886335408841883749829750123147841) (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361) := rfl
  have hBridge3 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt4 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge8 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge10 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge9.trans hBridge8
  have hInt11 : (165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (192574415787743177240681088944198855347131903886335408841883749829750123147841 : Int) * (20948341601091660561 : Int) * (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 : Int) = (4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801 : Int) * 165460945450703555234140502831160103282526569755779123750788700508115421206081505705079361 * 20168512814521949825809 := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogP4 * (q11EdgeS003G028082F03LogY ^ 2)) = N3.frac (4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801) (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801 : Int) * 3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 = (4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801 : Int) * 3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 := rfl
  have hBridge19 : (q11EdgeS003G028082F03LogP4 * (q11EdgeS003G028082F03LogY ^ 2)) = q11EdgeS003G028082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 4 q11EdgeS003G028082F03LogP4 q11EdgeS003G028082F03LogP5 q11EdgeS003G028082F03LogP4_exact hBridge19
theorem q11EdgeS003G028082F03LogP6_exact : (q11EdgeS003G028082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F03LogP6 := by
  have hBridge1 : q11EdgeS003G028082F03LogP6 = N3.frac (84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361) (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641) := rfl
  have hBridge2 : q11EdgeS003G028082F03LogP5 = N3.frac (4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801) (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049) := rfl
  have hBridge3 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hInt4 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge8 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge10 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge9.trans hBridge8
  have hInt11 : (3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4034114645552303064680227841653545309719620722993129580532996171573042596978969244410991191998801 : Int) * (20948341601091660561 : Int) * (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 : Int) = (84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361 : Int) * 3337101198625431970711306673277612467201756271660601300118916850117137000542438496430688103809654466200471028049 * 20168512814521949825809 := rfl
  have hBridge15 : (q11EdgeS003G028082F03LogP5 * (q11EdgeS003G028082F03LogY ^ 2)) = N3.frac (84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361) (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361 : Int) * 67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 = (84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361 : Int) * 67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 := rfl
  have hBridge19 : (q11EdgeS003G028082F03LogP5 * (q11EdgeS003G028082F03LogY ^ 2)) = q11EdgeS003G028082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03LogY ^ 2) 5 q11EdgeS003G028082F03LogP5 q11EdgeS003G028082F03LogP6 q11EdgeS003G028082F03LogP5_exact hBridge19
def q11EdgeS003G028082F03LogPositive : QI := ⟨((970378084285 : Rat) / 274877906944), ((1940756168571 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082F03LogPositive_exact : logPos q11EdgeS003G028082F03LogArgument q11EdgeS003G028082F03LogK = q11EdgeS003G028082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082F03LogArgument q11EdgeS003G028082F03LogK q11EdgeS003G028082F03LogDown q11EdgeS003G028082F03LogUp q11EdgeS003G028082F03LogY q11EdgeS003G028082F03LogH0 q11EdgeS003G028082F03LogP6 q11EdgeS003G028082F03LogPositive
    q11EdgeS003G028082F03LogDown_exact q11EdgeS003G028082F03LogUp_exact q11EdgeS003G028082F03LogY_exact q11EdgeS003G028082F03LogH0_exact q11EdgeS003G028082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F03LogDown = N3.frac (73296412567) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G028082F03LogUp = N3.frac (1172742601073) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082F03LogY = N3.frac (4576935831) (142015889303) := rfl
  have hBridge7 : q11EdgeS003G028082F03LogH0 = N3.frac (1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428) (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865) := rfl
  have hBridge8 : q11EdgeS003G028082F03LogP6 = N3.frac (84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361) (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (73296412567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73296412566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (142015889303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142015889302 rfl
  have hInt15 : (0 : Int) * 142015889303 ≤ (4576935831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4576935831 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G028082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4576935831 : Int) * (1285229059213936793339791216721461272536744964413092983229464571948589540366154310062357815028392885039515352756428 : Int) * (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 : Int) = (5882410932158688004006132577871542444952284291731105160477618494296576957213672521399489327946321677882821668905499928771668 : Int) * 142015889303 * 1284783961470791308723853069211880799872676164589331500545782987295097745208838821125814919966716969487181345798865 := rfl
  have hBridge21 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0) = N3.frac (5882410932158688004006132577871542444952284291731105160477618494296576957213672521399489327946321677882821668905499928771668) (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5882410932158688004006132577871542444952284291731105160477618494296576957213672521399489327946321677882821668905499928771668 : Int) * (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 : Int) = (11764821864317376008012265155743084889904568583462210320955236988593153914427345042798978655892643355765643337810999857543336 : Int) * 1 * 182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) = N3.frac (11764821864317376008012265155743084889904568583462210320955236988593153914427345042798978655892643355765643337810999857543336) (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9558289716373317804338887603336810282591035255962285506464900032162145383358538720485800642854797223089068704512602515645220993396076633353191223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4576935831 : Int) * (84508011652996449122750250911220012810311743568146492817239819310634650952536855681710292755137518897645069810987361 : Int) * (9558289716373317804338887603336810282591035255962285506464900032162145383358538720485800642854797223089068704512602515645220993396076633353191223 : Int) = (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991 : Int) * 142015889303 * 67304368287833583276905810662033384532028805190647065792045558347153262577338090384748140796246471842501987479967824651049926703116641 := rfl
  have hBridge31 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) = N3.frac (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991) (9558289716373317804338887603336810282591035255962285506464900032162145383358538720485800642854797223089068704512602515645220993396076633353191223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (142015889303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4576935831 : Int) * (4576935831 : Int) * (20168512814521949825809 : Int) = (20948341601091660561 : Int) * 142015889303 * 142015889303 := rfl
  have hBridge36 : (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) = N3.frac (20948341601091660561) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G028082F03LogY ^ 2) = (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogY) := pow_two q11EdgeS003G028082F03LogY
  have hBridge38 : (q11EdgeS003G028082F03LogY ^ 2) = N3.frac (20948341601091660561) (20168512814521949825809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20168512814521949825809 - (20948341601091660561 : Int) * 1) * (20168512814521949825809 : Int) = (20147564472920858165248 : Int) * 1 * 20168512814521949825809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2)) = N3.frac (20147564472920858165248) (20168512814521949825809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9558289716373317804338887603336810282591035255962285506464900032162145383358538720485800642854797223089068704512602515645220993396076633353191223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20168512814521949825809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9548361849111006931712520261257371551229626568124365773889748899343875639952210052238461429916046627155852950923292715010629875759434895831597056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20147564472920858165248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991 : Int) * 20168512814521949825809 * (9548361849111006931712520261257371551229626568124365773889748899343875639952210052238461429916046627155852950923292715010629875759434895831597056 : Int) = (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991 : Int) * 9558289716373317804338887603336810282591035255962285506464900032162145383358538720485800642854797223089068704512602515645220993396076633353191223 * (20147564472920858165248 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))) = N3.frac (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991) (9548361849111006931712520261257371551229626568124365773889748899343875639952210052238461429916046627155852950923292715010629875759434895831597056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9548361849111006931712520261257371551229626568124365773889748899343875639952210052238461429916046627155852950923292715010629875759434895831597056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991 : Int) * (4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 : Int) = (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991 : Int) * 1 * 9548361849111006931712520261257371551229626568124365773889748899343875639952210052238461429916046627155852950923292715010629875759434895831597056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2)))) = N3.frac (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991) (4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G028082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G028082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G028082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G028082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1172742601073 : Int) * 68719476736 - (73296412567 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS003G028082F03LogUp - q11EdgeS003G028082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1172742601072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (73296412567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1172742601072 : Int) = (1 : Int) * 1099511627776 * (73296412567 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G028082F03LogUp - q11EdgeS003G028082F03LogDown) / q11EdgeS003G028082F03LogDown) = N3.frac (1) (1172742601072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11764821864317376008012265155743084889904568583462210320955236988593153914427345042798978655892643355765643337810999857543336 : Int) * 4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 - (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991 : Int) * 182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095) * (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) = (16930893358840235812136527830435699522638756234027364683763387688158889387142574479670855494359327471408471547538523282440231185914065087418182447 : Int) * 182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 * 4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) = N3.frac (16930893358840235812136527830435699522638756234027364683763387688158889387142574479670855494359327471408471547538523282440231185914065087418182447) (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G028082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16930893358840235812136527830435699522638756234027364683763387688158889387142574479670855494359327471408471547538523282440231185914065087418182447 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040) * (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 : Int) = (17680428626575246613908557792757167381629371658881893903094916093110445995348365541478379615977918702353512866554223177366554773777374037817326507398634297256243 : Int) * 262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) + ((q11EdgeS003G028082F03LogK : Rat) * L2.lo)) = N3.frac (17680428626575246613908557792757167381629371658881893903094916093110445995348365541478379615977918702353512866554223177366554773777374037817326507398634297256243) (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11764821864317376008012265155743084889904568583462210320955236988593153914427345042798978655892643355765643337810999857543336 : Int) * 4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 + (386787746541164986505684140659803276555794825417133473232209063522809453294844215117695770272488619575071341538404450049031991 : Int) * 182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095) * (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) = (16930893358840235854683179949963848038264011706605725104900818484043571442685571467179895356792191134355006277512271435698078755138554592811701457 : Int) * 182459736850505715567541215672831261127149074684685110836280800807161256778143352638172749509659081583023174682458175943041095 * 4774180924555503465856260130628685775614813284062182886944874449671937819976105026119230714958023313577926475461646357505314937879717447915798528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) = N3.frac (16930893358840235854683179949963848038264011706605725104900818484043571442685571467179895356792191134355006277512271435698078755138554592811701457) (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1172742601072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((16930893358840235854683179949963848038264011706605725104900818484043571442685571467179895356792191134355006277512271435698078755138554592811701457 : Int) * 1172742601072 + (1 : Int) * 262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040) * (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) = (16930893359064138312571662261227753066963123964396451211611499644929274656896842324454290793129547500167116503657551562575579626728033296185709777 : Int) * 262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 * 1172742601072 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) + ((q11EdgeS003G028082F03LogUp - q11EdgeS003G028082F03LogDown) / q11EdgeS003G028082F03LogDown)) = N3.frac (16930893359064138312571662261227753066963123964396451211611499644929274656896842324454290793129547500167116503657551562575579626728033296185709777) (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G028082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16930893359064138312571662261227753066963123964396451211611499644929274656896842324454290793129547500167116503657551562575579626728033296185709777 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040) * (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 : Int) = (17680428626579517215214481906699214824970337678823070796637056779334191066066446220769975422085700091798654342283831421144197562122060945720644701557511141627597 : Int) * 262579950850552690622094307184577717658814730623420058781968094731956580098685776436557689322691282246785956150390549662792321583384459635368919040 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) + ((q11EdgeS003G028082F03LogUp - q11EdgeS003G028082F03LogDown) / q11EdgeS003G028082F03LogDown)) + ((q11EdgeS003G028082F03LogK : Rat) * L2.hi)) = N3.frac (17680428626579517215214481906699214824970337678823070796637056779334191066066446220769975422085700091798654342283831421144197562122060945720644701557511141627597) (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3881512337140 : Int) * 5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 ≤ (17680428626575246613908557792757167381629371658881893903094916093110445995348365541478379615977918702353512866554223177366554773777374037817326507398634297256243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4196396783610074015783840930117213929458417360437919263546148174852744614335969293415497469778731227378897036308005661405237815220244653833303495553591508205568 rfl
  have hInt114 : (17680428626575246613908557792757167381629371658881893903094916093110445995348365541478379615977918702353512866554223177366554773777374037817326507398634297256243 : Int) * 1099511627776 < ((3881512337140 : Int)+1) * 5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811918318977677193896607739022223129158501787500237985560604120297184052707445326727585898955462235885300430549724243967235359511667189187496504446408491794431 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) + ((q11EdgeS003G028082F03LogK : Rat) * L2.lo))) = N3.frac (3881512337140) 1099511627776 := root129_rdn_cert (3881512337140 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3881512337142 : Int)-1) * 5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 < (17680428626579517215214481906699214824970337678823070796637056779334191066066446220769975422085700091798654342283831421144197562122060945720644701557511141627597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3883657474481256678454472819022457240668980200177930375906997127795936829690874003494012509831027198187056924194921365166907310341919702115997810215251473334271 rfl
  have hInt118 : (17680428626579517215214481906699214824970337678823070796637056779334191066066446220769975422085700091798654342283831421144197562122060945720644701557511141627597 : Int) * 1099511627776 ≤ (3881512337142 : Int) * 5008315102587751209680448669139437058616919147938157249106752295149928667043414620143083368734193463264197466857729905372473174731911843020800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124657628106494531225975850116979817947938947760226873199755167353991837352540616649070858903166265077140542662808540205565864389992140904802189784748526665728 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) + ((q11EdgeS003G028082F03LogUp - q11EdgeS003G028082F03LogDown) / q11EdgeS003G028082F03LogDown)) + ((q11EdgeS003G028082F03LogK : Rat) * L2.hi))) = N3.frac (3881512337142) 1099511627776 := root129_rup_cert (3881512337142 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G028082F03LogPositive.lo = N3.frac (970378084285) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G028082F03LogPositive.hi = N3.frac (1940756168571) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3881512337140 : Int) * 274877906944 = (970378084285 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) + ((q11EdgeS003G028082F03LogK : Rat) * L2.lo))) = q11EdgeS003G028082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3881512337142 : Int) * 549755813888 = (1940756168571 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082F03LogY * q11EdgeS003G028082F03LogP6) / ((1 : Rat) - (q11EdgeS003G028082F03LogY ^ 2))))) + ((q11EdgeS003G028082F03LogUp - q11EdgeS003G028082F03LogDown) / q11EdgeS003G028082F03LogDown)) + ((q11EdgeS003G028082F03LogK : Rat) * L2.hi))) = q11EdgeS003G028082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G028082F03LogValue : QI := ⟨((970378084285 : Rat) / 274877906944), ((1940756168571 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082F03LogValue_exact : logI q11EdgeS003G028082F03LogArgument = q11EdgeS003G028082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082F03LogArgument q11EdgeS003G028082F03LogK q11EdgeS003G028082F03LogPositive q11EdgeS003G028082F03LogValue q11EdgeS003G028082F03LogK_exact q11EdgeS003G028082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F03LogArgument = N3.frac (1451815837624676873681050424901697120653481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (1451815837624676873681050424901697120653481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1451815837624676873681050424901697120653480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F03LogPositive.lo = N3.frac (970378084285) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G028082F03LogPositive.hi = N3.frac (1940756168571) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G028082F03LogValue.lo = N3.frac (970378084285) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G028082F03LogValue.hi = N3.frac (1940756168571) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (970378084285 : Int) * 274877906944 = (970378084285 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G028082F03LogPositive.lo = q11EdgeS003G028082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1940756168571 : Int) * 549755813888 = (1940756168571 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G028082F03LogPositive.hi = q11EdgeS003G028082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082F03AtanMagnitude : Rat := ((1202192993719987324941 : Rat) / 80918746130000000000)
def q11EdgeS003G028082F03AtanReduced : Rat := ((80918746130000000000 : Rat) / 1202192993719987324941)
def q11EdgeS003G028082F03AtanRatio : Rat := ((80918746130000000000 : Rat) / 1202192993719987324941)
def q11EdgeS003G028082F03AtanDown : Rat := ((74007337207 : Rat) / 1099511627776)
def q11EdgeS003G028082F03AtanUp : Rat := ((9250917151 : Rat) / 137438953472)
def q11EdgeS003G028082F03AtanIndex : Nat := 0
theorem q11EdgeS003G028082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082F03AtanArgument = q11EdgeS003G028082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082F03AtanArgument = N3.frac (1202192993719987324941) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (1202192993719987324941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1202192993719987324941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082F03AtanMagnitude = N3.frac (1202192993719987324941) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1202192993719987324941 : Int) * 80918746130000000000 = (1202192993719987324941 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082F03AtanArgument = q11EdgeS003G028082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082F03AtanMagnitude = q11EdgeS003G028082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G028082F03AtanMagnitude = N3.frac (1202192993719987324941) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (1202192993719987324941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121274247589987324940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (1202192993719987324941 : Int) = (80918746130000000000 : Int) * 1 * (1202192993719987324941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082F03AtanMagnitude) = N3.frac (80918746130000000000) (1202192993719987324941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082F03AtanReduced = N3.frac (80918746130000000000) (1202192993719987324941) := rfl
  have hInt14 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 1202192993719987324941 = (80918746130000000000 : Int) * 1202192993719987324941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082F03AtanMagnitude) = q11EdgeS003G028082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082F03AtanIndex_exact : atIdx q11EdgeS003G028082F03AtanReduced = q11EdgeS003G028082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G028082F03AtanReduced = N3.frac (80918746130000000000) (1202192993719987324941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1202192993719987324941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202192993719987324940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (80918746130000000000 : Int) * 8 < (1 : Int) * 1202192993719987324941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554843024679987324940 rfl
  have hBridge13 : q11EdgeS003G028082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G028082F03AtanIndex]
theorem q11EdgeS003G028082F03AtanRatio_exact : (q11EdgeS003G028082F03AtanReduced - (q11EdgeS003G028082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082F03AtanReduced * ((q11EdgeS003G028082F03AtanIndex : Rat) / 4)) = q11EdgeS003G028082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G028082F03AtanReduced = N3.frac (80918746130000000000) (1202192993719987324941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G028082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G028082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G028082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 1 - (0 : Int) * 1202192993719987324941) * (1202192993719987324941 : Int) = (80918746130000000000 : Int) * 1202192993719987324941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G028082F03AtanReduced - ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (80918746130000000000) (1202192993719987324941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1202192993719987324941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G028082F03AtanReduced * ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082F03AtanReduced * ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (80918746130000000000 : Int) * 1 * (1202192993719987324941 : Int) = (80918746130000000000 : Int) * 1202192993719987324941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F03AtanReduced - ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F03AtanReduced * ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (80918746130000000000) (1202192993719987324941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082F03AtanRatio = N3.frac (80918746130000000000) (1202192993719987324941) := rfl
  have hInt35 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1202192993719987324941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (80918746130000000000 : Int) * 1202192993719987324941 = (80918746130000000000 : Int) * 1202192993719987324941 := rfl
  have hBridge38 : ((q11EdgeS003G028082F03AtanReduced - ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F03AtanReduced * ((q11EdgeS003G028082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082F03AtanDown_exact : rdn q11EdgeS003G028082F03AtanRatio = q11EdgeS003G028082F03AtanDown := by
  have hBridge1 : q11EdgeS003G028082F03AtanRatio = N3.frac (80918746130000000000) (1202192993719987324941) := rfl
  have hInt2 : 0 < (1202192993719987324941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74007337207 : Int) * 1202192993719987324941 ≤ (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 861265214205531620213 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 < ((74007337207 : Int)+1) * 1202192993719987324941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340927779514455704727 rfl
  have hBridge5 : (rdn q11EdgeS003G028082F03AtanRatio) = N3.frac (74007337207) 1099511627776 := root129_rdn_cert (74007337207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74007337207 : Int) * 1099511627776 = (74007337207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082F03AtanRatio) = q11EdgeS003G028082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082F03AtanUp_exact : rup q11EdgeS003G028082F03AtanRatio = q11EdgeS003G028082F03AtanUp := by
  have hBridge1 : q11EdgeS003G028082F03AtanRatio = N3.frac (80918746130000000000) (1202192993719987324941) := rfl
  have hInt2 : 0 < (1202192993719987324941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74007337208 : Int)-1) * 1202192993719987324941 < (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 861265214205531620212 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 ≤ (74007337208 : Int) * 1202192993719987324941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340927779514455704728 rfl
  have hBridge5 : (rup q11EdgeS003G028082F03AtanRatio) = N3.frac (74007337208) 1099511627776 := root129_rup_cert (74007337208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F03AtanUp = N3.frac (9250917151) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74007337208 : Int) * 137438953472 = (9250917151 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082F03AtanRatio) = q11EdgeS003G028082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082F03AtanH0 : Rat := ((8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G028082F03AtanH1 : Rat := ((2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G028082F03AtanH2 : Rat := ((1220476565317963445331007419555750833047200717605451434783698742155003396213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G028082F03AtanH3 : Rat := ((144180704920600995709054229562892722440327428641439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G028082F03AtanH4 : Rat := ((13248890242116685462720295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F03AtanP1 : Rat := ((5477085960470606560849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082F03AtanP2 : Rat := ((29998470618384226774441357695194123539600801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082F03AtanP3 : Rat := ((164304202259542243440196422351273645311418598856260327616975640049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082F03AtanP4 : Rat := ((899908239442061733131603594580815839580957399893393658893096533447654533754070439841601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082F03AtanP5 : Rat := ((4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082F03AtanP6 : Rat := ((26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082F03AtanH6_exact : hsum (-q11EdgeS003G028082F03AtanDown ^ 2) 6 0 = q11EdgeS003G028082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge8 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (-5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082F03AtanH5_exact : hsum (-q11EdgeS003G028082F03AtanDown ^ 2) 5 1 = q11EdgeS003G028082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge8 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (-5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5477085960470606560849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH6)) = q11EdgeS003G028082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F03AtanDown ^ 2) 5 0 q11EdgeS003G028082F03AtanH6 q11EdgeS003G028082F03AtanH5 q11EdgeS003G028082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e5d89cb1325c5eb : q11EdgeS003G028082F03AtanH4 = N3.frac (13248890242116685462720295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanH4_exact : hsum (-q11EdgeS003G028082F03AtanDown ^ 2) 4 2 = q11EdgeS003G028082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge8 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (-5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F03AtanH4 = N3.frac (13248890242116685462720295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e5d89cb1325c5eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5477085960470606560849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5477085960470606560849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH5) = N3.frac (-5477085960470606560849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5477085960470606560849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248890242116685462720295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH5)) = N3.frac (13248890242116685462720295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248890242116685462720295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248890242116685462720295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH5)) = q11EdgeS003G028082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F03AtanDown ^ 2) 4 1 q11EdgeS003G028082F03AtanH5 q11EdgeS003G028082F03AtanH4 q11EdgeS003G028082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6bfdfbd4cf7ca3e0 : q11EdgeS003G028082F03AtanH3 = N3.frac (144180704920600995709054229562892722440327428641439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanH3_exact : hsum (-q11EdgeS003G028082F03AtanDown ^ 2) 3 3 = q11EdgeS003G028082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge8 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (-5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F03AtanH3 = N3.frac (144180704920600995709054229562892722440327428641439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bfdfbd4cf7ca3e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F03AtanH4 = N3.frac (13248890242116685462720295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e5d89cb1325c5eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5477085960470606560849 : Int) * (13248890242116685462720295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-72565310736913313301509839431328072229984730455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH4) = N3.frac (-72565310736913313301509839431328072229984730455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-72565310736913313301509839431328072229984730455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144180704920600995709054229562892722440327428641439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH4)) = N3.frac (144180704920600995709054229562892722440327428641439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144180704920600995709054229562892722440327428641439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144180704920600995709054229562892722440327428641439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH4)) = q11EdgeS003G028082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F03AtanDown ^ 2) 3 2 q11EdgeS003G028082F03AtanH4 q11EdgeS003G028082F03AtanH3 q11EdgeS003G028082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ddb7f459ac5e57dc : q11EdgeS003G028082F03AtanH2 = N3.frac (1220476565317963445331007419555750833047200717605451434783698742155003396213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanH2_exact : hsum (-q11EdgeS003G028082F03AtanDown ^ 2) 2 4 = q11EdgeS003G028082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge8 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (-5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F03AtanH2 = N3.frac (1220476565317963445331007419555750833047200717605451434783698742155003396213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddb7f459ac5e57dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F03AtanH3 = N3.frac (144180704920600995709054229562892722440327428641439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bfdfbd4cf7ca3e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5477085960470606560849 : Int) * (144180704920600995709054229562892722440327428641439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-789690114691379014043549691818339684249124585870500638914871068156421711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH3) = N3.frac (-789690114691379014043549691818339684249124585870500638914871068156421711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-789690114691379014043549691818339684249124585870500638914871068156421711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220476565317963445331007419555750833047200717605451434783698742155003396213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH3)) = N3.frac (1220476565317963445331007419555750833047200717605451434783698742155003396213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220476565317963445331007419555750833047200717605451434783698742155003396213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220476565317963445331007419555750833047200717605451434783698742155003396213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH3)) = q11EdgeS003G028082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F03AtanDown ^ 2) 2 3 q11EdgeS003G028082F03AtanH3 q11EdgeS003G028082F03AtanH2 q11EdgeS003G028082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27825e745868ad0c : q11EdgeS003G028082F03AtanH1 = N3.frac (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanH1_exact : hsum (-q11EdgeS003G028082F03AtanDown ^ 2) 1 5 = q11EdgeS003G028082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge8 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (-5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F03AtanH1 = N3.frac (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27825e745868ad0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F03AtanH2 = N3.frac (1220476565317963445331007419555750833047200717605451434783698742155003396213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddb7f459ac5e57dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5477085960470606560849 : Int) * (1220476565317963445331007419555750833047200717605451434783698742155003396213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6684655060986404801216774977472556753078760994659052777514558363744478322403792836649714840664837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH2) = N3.frac (-6684655060986404801216774977472556753078760994659052777514558363744478322403792836649714840664837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6684655060986404801216774977472556753078760994659052777514558363744478322403792836649714840664837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH2)) = N3.frac (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH2)) = q11EdgeS003G028082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F03AtanDown ^ 2) 1 4 q11EdgeS003G028082F03AtanH2 q11EdgeS003G028082F03AtanH1 q11EdgeS003G028082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a463819891f92d23 : q11EdgeS003G028082F03AtanH0 = N3.frac (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanH0_exact : hsum (-q11EdgeS003G028082F03AtanDown ^ 2) 0 6 = q11EdgeS003G028082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge8 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (-5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F03AtanH0 = N3.frac (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a463819891f92d23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F03AtanH1 = N3.frac (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27825e745868ad0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5477085960470606560849 : Int) * (2460380371427664740365033295648360135613044962327274896511318498670919304954236042439871495571080443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13475714789763918850018327666166731223910355557078892596724239136396174772319799982087098783863355207790092582503353376107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH1) = N3.frac (-13475714789763918850018327666166731223910355557078892596724239136396174772319799982087098783863355207790092582503353376107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13475714789763918850018327666166731223910355557078892596724239136396174772319799982087098783863355207790092582503353376107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH1)) = N3.frac (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F03AtanDown ^ 2)) * q11EdgeS003G028082F03AtanH1)) = q11EdgeS003G028082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F03AtanDown ^ 2) 0 5 q11EdgeS003G028082F03AtanH1 q11EdgeS003G028082F03AtanH0 q11EdgeS003G028082F03AtanH1_exact hBridge33
theorem q11EdgeS003G028082F03AtanP0_exact : (q11EdgeS003G028082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f28f11d4357d4e05 : q11EdgeS003G028082F03AtanP1 = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanP1_exact : (q11EdgeS003G028082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G028082F03AtanP1 = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f28f11d4357d4e05
  have hBridge2 : q11EdgeS003G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge10 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5477085960470606560849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03AtanP0 * (q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5477085960470606560849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5477085960470606560849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F03AtanP0 * (q11EdgeS003G028082F03AtanDown ^ 2)) = q11EdgeS003G028082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03AtanDown ^ 2) 0 q11EdgeS003G028082F03AtanP0 q11EdgeS003G028082F03AtanP1 q11EdgeS003G028082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1fb292be6738ac4 : q11EdgeS003G028082F03AtanP2 = N3.frac (29998470618384226774441357695194123539600801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanP2_exact : (q11EdgeS003G028082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G028082F03AtanP2 = N3.frac (29998470618384226774441357695194123539600801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1fb292be6738ac4
  have hBridge2 : q11EdgeS003G028082F03AtanP1 = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f28f11d4357d4e05
  have hBridge3 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge10 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5477085960470606560849 : Int) * (5477085960470606560849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29998470618384226774441357695194123539600801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03AtanP1 * (q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (29998470618384226774441357695194123539600801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29998470618384226774441357695194123539600801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29998470618384226774441357695194123539600801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F03AtanP1 * (q11EdgeS003G028082F03AtanDown ^ 2)) = q11EdgeS003G028082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03AtanDown ^ 2) 1 q11EdgeS003G028082F03AtanP1 q11EdgeS003G028082F03AtanP2 q11EdgeS003G028082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b3056c166c7dd197 : q11EdgeS003G028082F03AtanP3 = N3.frac (164304202259542243440196422351273645311418598856260327616975640049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanP3_exact : (q11EdgeS003G028082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G028082F03AtanP3 = N3.frac (164304202259542243440196422351273645311418598856260327616975640049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3056c166c7dd197
  have hBridge2 : q11EdgeS003G028082F03AtanP2 = N3.frac (29998470618384226774441357695194123539600801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1fb292be6738ac4
  have hBridge3 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge10 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29998470618384226774441357695194123539600801 : Int) * (5477085960470606560849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (164304202259542243440196422351273645311418598856260327616975640049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03AtanP2 * (q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (164304202259542243440196422351273645311418598856260327616975640049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164304202259542243440196422351273645311418598856260327616975640049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (164304202259542243440196422351273645311418598856260327616975640049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F03AtanP2 * (q11EdgeS003G028082F03AtanDown ^ 2)) = q11EdgeS003G028082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03AtanDown ^ 2) 2 q11EdgeS003G028082F03AtanP2 q11EdgeS003G028082F03AtanP3 q11EdgeS003G028082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6848243d5180700 : q11EdgeS003G028082F03AtanP4 = N3.frac (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanP4_exact : (q11EdgeS003G028082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G028082F03AtanP4 = N3.frac (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6848243d5180700
  have hBridge2 : q11EdgeS003G028082F03AtanP3 = N3.frac (164304202259542243440196422351273645311418598856260327616975640049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3056c166c7dd197
  have hBridge3 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge10 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164304202259542243440196422351273645311418598856260327616975640049 : Int) * (5477085960470606560849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03AtanP3 * (q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F03AtanP3 * (q11EdgeS003G028082F03AtanDown ^ 2)) = q11EdgeS003G028082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03AtanDown ^ 2) 3 q11EdgeS003G028082F03AtanP3 q11EdgeS003G028082F03AtanP4 q11EdgeS003G028082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e557fa24d8c08ca4 : q11EdgeS003G028082F03AtanP5 = N3.frac (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanP5_exact : (q11EdgeS003G028082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G028082F03AtanP5 = N3.frac (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e557fa24d8c08ca4
  have hBridge2 : q11EdgeS003G028082F03AtanP4 = N3.frac (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6848243d5180700
  have hBridge3 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge10 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (899908239442061733131603594580815839580957399893393658893096533447654533754070439841601 : Int) * (5477085960470606560849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03AtanP4 * (q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F03AtanP4 * (q11EdgeS003G028082F03AtanDown ^ 2)) = q11EdgeS003G028082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03AtanDown ^ 2) 4 q11EdgeS003G028082F03AtanP4 q11EdgeS003G028082F03AtanP5 q11EdgeS003G028082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b8a3a295b8fd8236 : q11EdgeS003G028082F03AtanP6 = N3.frac (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanP6_exact : (q11EdgeS003G028082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G028082F03AtanP6 = N3.frac (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b8a3a295b8fd8236
  have hBridge2 : q11EdgeS003G028082F03AtanP5 = N3.frac (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e557fa24d8c08ca4
  have hBridge3 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74007337207 : Int) * (74007337207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5477085960470606560849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F03AtanDown ^ 2) = (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanDown) := pow_two q11EdgeS003G028082F03AtanDown
  have hBridge10 : (q11EdgeS003G028082F03AtanDown ^ 2) = N3.frac (5477085960470606560849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4928874783959937273631879966987130926672517894372030757151015353317803825508729896002923135870708594928079249 : Int) * (5477085960470606560849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F03AtanP5 * (q11EdgeS003G028082F03AtanDown ^ 2)) = N3.frac (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F03AtanP5 * (q11EdgeS003G028082F03AtanDown ^ 2)) = q11EdgeS003G028082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F03AtanDown ^ 2) 5 q11EdgeS003G028082F03AtanP5 q11EdgeS003G028082F03AtanP6 q11EdgeS003G028082F03AtanP5_exact hBridge19
def q11EdgeS003G028082F03AtanSeries : QI := ⟨((10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Rat) / (45045 * 2 ^ 520)), ((10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G028082F03AtanShifted : QI := ⟨((10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Rat) / (45045 * 2 ^ 520)), ((10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G028082F03AtanPositive : QI := ⟨((4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G028082F03AtanValue : QI := ⟨((826606475261 : Rat) / 549755813888), ((413303237631 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_63a231f96e327e92 : q11EdgeS003G028082F03AtanSeries.lo = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_214b3233c152d702 : q11EdgeS003G028082F03AtanSeries.hi = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanSeries_exact : atser q11EdgeS003G028082F03AtanRatio = q11EdgeS003G028082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082F03AtanRatio q11EdgeS003G028082F03AtanDown q11EdgeS003G028082F03AtanUp q11EdgeS003G028082F03AtanH0 q11EdgeS003G028082F03AtanP6 q11EdgeS003G028082F03AtanSeries
    q11EdgeS003G028082F03AtanDown_exact q11EdgeS003G028082F03AtanUp_exact q11EdgeS003G028082F03AtanH0_exact q11EdgeS003G028082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F03AtanDown = N3.frac (74007337207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082F03AtanUp = N3.frac (9250917151) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G028082F03AtanH0 = N3.frac (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a463819891f92d23
  have hBridge7 : q11EdgeS003G028082F03AtanP6 = N3.frac (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b8a3a295b8fd8236
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74007337207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74007337207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (74007337207 : Int) * (8934020112781374344307741603324269413328520216596180579361510431276947835516034939409634050331814230717614398303066711171733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (661183039100731341768081553817842038639119855939950213885071927244361078068783968616482600667375786012799786369813466675902918217569731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanH0) = N3.frac (661183039100731341768081553817842038639119855939950213885071927244361078068783968616482600667375786012799786369813466675902918217569731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74007337207 : Int) * (26995870880144566454824591925332142782070030618756852726233828238560271599481442650874189500620635509154918583441012459873212722401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1997892519423490810531024106654225256348527869491153258852424181581648860456328372602078115705250307908666195207349775511325410413173289674007 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanP6) = N3.frac (1997892519423490810531024106654225256348527869491153258852424181581648860456328372602078115705250307908666195207349775511325410413173289674007) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1997892519423490810531024106654225256348527869491153258852424181581648860456328372602078115705250307908666195207349775511325410413173289674007 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1997892519423490810531024106654225256348527869491153258852424181581648860456328372602078115705250307908666195207349775511325410413173289674007 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanP6) / (13 : Rat)) = N3.frac (1997892519423490810531024106654225256348527869491153258852424181581648860456328372602078115705250307908666195207349775511325410413173289674007) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((661183039100731341768081553817842038639119855939950213885071927244361078068783968616482600667375786012799786369813466675902918217569731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1997892519423490810531024106654225256348527869491153258852424181581648860456328372602078115705250307908666195207349775511325410413173289674007 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanH0) - ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanP6) / (13 : Rat))) = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((661183039100731341768081553817842038639119855939950213885071927244361078068783968616482600667375786012799786369813466675902918217569731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1997892519423490810531024106654225256348527869491153258852424181581648860456328372602078115705250307908666195207349775511325410413173289674007 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10391176216981866527173538924688747286763564835809663128550198616921630939890973834375513053280953658041041546030214509981490801541113443477247156598304033096783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanH0) + ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanP6) / (13 : Rat))) = N3.frac (10391176216981866527173538924688747286763564835809663128550198616921630939890973834375513053280953658041041546030214509981490801541113443477247156598304033096783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9250917151 : Int) * 1099511627776 - (74007337207 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G028082F03AtanUp - q11EdgeS003G028082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10391176216981866527173538924688747286763564835809663128550198616921630939890973834375513053280953658041041546030214509981490801541113443477247156598304033096783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanH0) + ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F03AtanUp - q11EdgeS003G028082F03AtanDown)) = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082F03AtanSeries.lo = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63a231f96e327e92
  have hBridge52 : q11EdgeS003G028082F03AtanSeries.hi = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_214b3233c152d702
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanH0) - ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanP6) / (13 : Rat))) = q11EdgeS003G028082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanH0) + ((q11EdgeS003G028082F03AtanDown * q11EdgeS003G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F03AtanUp - q11EdgeS003G028082F03AtanDown)) = q11EdgeS003G028082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf42b3e1b8e6ae22 : q11EdgeS003G028082F03AtanShifted.lo = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5ecf3333f10c3ed : q11EdgeS003G028082F03AtanShifted.hi = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanShifted_exact : atanS q11EdgeS003G028082F03AtanReduced = q11EdgeS003G028082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082F03AtanReduced q11EdgeS003G028082F03AtanRatio q11EdgeS003G028082F03AtanIndex q11EdgeS003G028082F03AtanSeries q11EdgeS003G028082F03AtanShifted
    q11EdgeS003G028082F03AtanIndex_exact q11EdgeS003G028082F03AtanRatio_exact q11EdgeS003G028082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F03AtanSeries.lo = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63a231f96e327e92
  have hBridge5 : q11EdgeS003G028082F03AtanSeries.hi = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_214b3233c152d702
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G028082F03AtanSeries.lo) = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G028082F03AtanSeries.hi) = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G028082F03AtanShifted.lo = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf42b3e1b8e6ae22
  have hBridge17 : q11EdgeS003G028082F03AtanShifted.hi = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5ecf3333f10c3ed
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G028082F03AtanSeries.lo) = q11EdgeS003G028082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G028082F03AtanSeries.hi) = q11EdgeS003G028082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G028082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e9422e68d4fc646b : q11EdgeS003G028082F03AtanPositive.lo = N3.frac (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb1e02586a54d45c : q11EdgeS003G028082F03AtanPositive.hi = N3.frac (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F03AtanPositive_exact : atanP q11EdgeS003G028082F03AtanMagnitude = q11EdgeS003G028082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082F03AtanMagnitude q11EdgeS003G028082F03AtanReduced q11EdgeS003G028082F03AtanShifted q11EdgeS003G028082F03AtanPositive
    q11EdgeS003G028082F03AtanReduced_exact q11EdgeS003G028082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F03AtanMagnitude = N3.frac (1202192993719987324941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (1202192993719987324941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121274247589987324940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082F03AtanShifted.lo = N3.frac (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf42b3e1b8e6ae22
  have hBridge24 : q11EdgeS003G028082F03AtanShifted.hi = N3.frac (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5ecf3333f10c3ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10391176217122485690622522794751331333979598012052108731886542242412081665137298704350649395639272846453536541871108914093854562869438897541720697409925874074703 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F03AtanShifted.hi) = N3.frac (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10391176216981852681778379319897430306766505722028636633252063043229547092591395473548910090925331525639699708645580702924758014607169149992152993307406592228273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F03AtanShifted.lo) = N3.frac (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082F03AtanPositive.lo = N3.frac (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9422e68d4fc646b
  have hBridge46 : q11EdgeS003G028082F03AtanPositive.hi = N3.frac (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1e02586a54d45c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F03AtanShifted.hi) = q11EdgeS003G028082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F03AtanShifted.lo) = q11EdgeS003G028082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082F03AtanValue_exact : atanI q11EdgeS003G028082F03AtanArgument = q11EdgeS003G028082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082F03AtanArgument q11EdgeS003G028082F03AtanMagnitude q11EdgeS003G028082F03AtanPositive q11EdgeS003G028082F03AtanValue
    q11EdgeS003G028082F03AtanMagnitude_exact q11EdgeS003G028082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F03AtanArgument = N3.frac (1202192993719987324941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (1202192993719987324941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1202192993719987324941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F03AtanPositive.lo = N3.frac (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9422e68d4fc646b
  have hBridge10 : q11EdgeS003G028082F03AtanPositive.hi = N3.frac (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1e02586a54d45c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1653212950522 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1456533906076367185734416714223684025311816359162409851280935762962775635731641080375151953680658607672862730845938474568581548077910630291399154661755336640112748749737951232 rfl
  have hInt13 : (4434078638181675998645989088527194007678084781855825986704842570635196311674623079233294801836286505666187283575136931403143892963974027999768672001887427570863445891009280557 : Int) * 1099511627776 < ((1653212950522 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1492463692577267024960465883648300050920156460117787217564561430555031301449330226119186072495748447504371082884580393403622278344277520310344515843513501759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G028082F03AtanPositive.lo) = N3.frac (1653212950522) 1099511627776 := root129_rdn_cert (1653212950522 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1653212950524 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1456824281270150490823479071667665737450093352460006533188732787324712002837979543183102305259741993665439401037806243968488875452425885187299912143841257145878453218101428223 rfl
  have hInt17 : (4434078638184358360432205929297063989705930004209952449494649575218935068864589991447560077533123165345285195042870624759495312968415153596297165958951815319539240354375468499 : Int) * 1099511627776 ≤ (1653212950524 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1492173317383483719871403526204318338781879466820190535656764406193094934342991763311235720916665061511794412692712624003714950969762265414443758361427581254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G028082F03AtanPositive.hi) = N3.frac (1653212950524) 1099511627776 := root129_rup_cert (1653212950524 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082F03AtanValue.lo = N3.frac (826606475261) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G028082F03AtanValue.hi = N3.frac (413303237631) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653212950522 : Int) * 549755813888 = (826606475261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082F03AtanPositive.lo) = q11EdgeS003G028082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653212950524 : Int) * 274877906944 = (413303237631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082F03AtanPositive.hi) = q11EdgeS003G028082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082F03 : EV := ⟨⟨((5552255801271 : Rat) / 1099511627776), ((5552255801279 : Rat) / 1099511627776)⟩, ⟨((970378084285 : Rat) / 549755813888), ((1940756168571 : Rat) / 1099511627776)⟩, ⟨((826606475261 : Rat) / 549755813888), ((413303237631 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G028082F03AtU_exact : edge q11EdgeS003G028082F03U q11EdgeS003G028082Y = q11EdgeS003G028082F03 := by
  refine q11Edge082_exact q11EdgeS003G028082F03U q11EdgeS003G028082Y q11EdgeS003G028082F03LogArgument q11EdgeS003G028082F03AtanArgument q11EdgeS003G028082F03LogValue q11EdgeS003G028082F03AtanValue q11EdgeS003G028082F03
    q11EdgeS003G028082F03LogArgument_exact q11EdgeS003G028082F03AtanArgument_exact q11EdgeS003G028082F03LogValue_exact q11EdgeS003G028082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F03U = N3.frac (1202192993719987324941) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (1202192993719987324941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1202192993719987324941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082F03LogValue.lo = N3.frac (970378084285) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G028082F03LogValue.hi = N3.frac (1940756168571) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (970378084285 : Int) * (549755813888 : Int) = (970378084285 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.lo) = N3.frac (970378084285) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1940756168571 : Int) * (1099511627776 : Int) = (1940756168571 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.hi) = N3.frac (1940756168571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082F03AtanValue.lo = N3.frac (826606475261) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G028082F03AtanValue.hi = N3.frac (413303237631) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((970378084285 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (420622270397 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.lo) - (1 : Rat)) = N3.frac (420622270397) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1202192993719987324941 : Int) * (420622270397 : Int) * (113383319886491953130331176960000 : Int) = (505669146473867431494746004071577 : Int) * 206243057412379045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.lo) - (1 : Rat))) = N3.frac (505669146473867431494746004071577) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (826606475261 : Int) * (177161437322643676766142464 : Int) = (104512436751654663265515625 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.lo) = N3.frac (104512436751654663265515625) (177161437322643676766142464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((505669146473867431494746004071577 : Int) * 177161437322643676766142464 + (104512436751654663265515625 : Int) * 113383319886491953130331176960000) * (113383319886491953130331176960000 : Int) = (572557105994926415984676004071577 : Int) * 113383319886491953130331176960000 * 177161437322643676766142464 := rfl
  have hBridge57 : ((q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.lo)) = N3.frac (572557105994926415984676004071577) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1940756168571 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (841244540795 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.hi) - (1 : Rat)) = N3.frac (841244540795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (45353327954596781252132470784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1202192993719987324941 : Int) * (841244540795 : Int) * (45353327954596781252132470784000 : Int) = (202267658589787411196642399093619 : Int) * 206243057412379045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.hi) - (1 : Rat))) = N3.frac (202267658589787411196642399093619) (45353327954596781252132470784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (413303237631 : Int) * (88580718661321838383071232 : Int) = (52256218375890549403171875 : Int) * 41248611482475809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.hi) = N3.frac (52256218375890549403171875) (88580718661321838383071232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (45353327954596781252132470784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (45353327954596781252132470784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((202267658589787411196642399093619 : Int) * 88580718661321838383071232 + (52256218375890549403171875 : Int) * 45353327954596781252132470784000) * (45353327954596781252132470784000 : Int) = (229022842398243372491066399093619 : Int) * 45353327954596781252132470784000 * 88580718661321838383071232 := rfl
  have hBridge77 : ((q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.hi)) = N3.frac (229022842398243372491066399093619) (45353327954596781252132470784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (113383319886491953130331176960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5552255801271 : Int) * 113383319886491953130331176960000 ≤ (572557105994926415984676004071577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56823639712113483069536969162752 rfl
  have hInt80 : (572557105994926415984676004071577 : Int) * 1099511627776 < ((5552255801271 : Int)+1) * 113383319886491953130331176960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56559680174378470060794207797247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.lo))) = N3.frac (5552255801271) 1099511627776 := root129_rdn_cert (5552255801271 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (45353327954596781252132470784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5552255801279 : Int)-1) * 45353327954596781252132470784000 < (229022842398243372491066399093619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5209636197856766504032842809343 rfl
  have hInt84 : (229022842398243372491066399093619 : Int) * 1099511627776 ≤ (5552255801279 : Int) * 45353327954596781252132470784000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40143691756740014748099627974656 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.hi))) = N3.frac (5552255801279) 1099511627776 := root129_rup_cert (5552255801279 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082F03.g.lo = N3.frac (5552255801271) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5552255801271 : Int) * 1099511627776 = (5552255801271 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.lo))) = q11EdgeS003G028082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082F03.g.hi = N3.frac (5552255801279) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5552255801279 : Int) * 1099511627776 = (5552255801279 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F03AtanValue.hi))) = q11EdgeS003G028082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082F03.l.lo = N3.frac (970378084285) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (970378084285 : Int) * 549755813888 = (970378084285 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.lo) = q11EdgeS003G028082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082F03.l.hi = N3.frac (1940756168571) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1940756168571 : Int) * 1099511627776 = (1940756168571 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F03LogValue.hi) = q11EdgeS003G028082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082F03.a.lo = N3.frac (826606475261) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (826606475261 : Int) * 549755813888 = (826606475261 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G028082F03AtanValue.lo = q11EdgeS003G028082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082F03.a.hi = N3.frac (413303237631) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (413303237631 : Int) * 274877906944 = (413303237631 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G028082F03AtanValue.hi = q11EdgeS003G028082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082F03_exact : edge (q11EdgeS003G028082X + frequencyEdge 3) q11EdgeS003G028082Y = q11EdgeS003G028082F03 := by
  rw [q11EdgeS003G028082F03U_exact]
  exact q11EdgeS003G028082F03AtU_exact

end Li2Lean.P0.Q11Data
end
