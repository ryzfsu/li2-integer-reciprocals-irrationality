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
def q11EdgeS003G028082E2U : Rat := ((67856177951902577441 : Rat) / 206243057412379045000)
def q11EdgeS003G028082E2LogArgument : Rat := ((11152304361491659446203923052819002108481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082E2AtanArgument : Rat := ((67856177951902577441 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082E2U_exact : q11EdgeS003G028082X - 2 = q11EdgeS003G028082E2U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 1 - (2 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (67856177951902577441 : Int) * 206243057412379045000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082X - (2 : Rat)) = N3.frac (67856177951902577441) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082E2U = N3.frac (67856177951902577441) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67856177951902577441 : Int) * 206243057412379045000 = (67856177951902577441 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X - (2 : Rat)) = q11EdgeS003G028082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082E2LogArgument_exact : q11EdgeS003G028082E2U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082E2LogArgument := by
  have hBridge1 : q11EdgeS003G028082E2U = N3.frac (67856177951902577441) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67856177951902577441 : Int) * (67856177951902577441 : Int) * (42536198730805878937137606755112025000000 : Int) = (4604460886240269469303923052819002108481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082E2U * q11EdgeS003G028082E2U) = N3.frac (4604460886240269469303923052819002108481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2U ^ 2) = (q11EdgeS003G028082E2U * q11EdgeS003G028082E2U) := pow_two q11EdgeS003G028082E2U
  have hBridge8 : (q11EdgeS003G028082E2U ^ 2) = N3.frac (4604460886240269469303923052819002108481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4604460886240269469303923052819002108481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (11152304361491659446203923052819002108481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082E2U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (11152304361491659446203923052819002108481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082E2LogArgument = N3.frac (11152304361491659446203923052819002108481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11152304361491659446203923052819002108481 : Int) * 42536198730805878937137606755112025000000 = (11152304361491659446203923052819002108481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082E2U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082E2AtanArgument_exact : q11EdgeS003G028082E2U / q11EdgeS003G028082Y = q11EdgeS003G028082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G028082E2U = N3.frac (67856177951902577441) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (67856177951902577441 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (67856177951902577441 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082E2U / q11EdgeS003G028082Y) = N3.frac (67856177951902577441) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082E2AtanArgument = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67856177951902577441 : Int) * 80918746130000000000 = (67856177951902577441 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082E2U / q11EdgeS003G028082Y) = q11EdgeS003G028082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082E2LogK : Int := -2
def q11EdgeS003G028082E2LogDown : Rat := ((1153096768195 : Rat) / 1099511627776)
def q11EdgeS003G028082E2LogUp : Rat := ((288274192049 : Rat) / 274877906944)
def q11EdgeS003G028082E2LogY : Rat := ((53585140419 : Rat) / 2252608395971)
theorem q11EdgeS003G028082E2LogK_exact : logRed q11EdgeS003G028082E2LogArgument = q11EdgeS003G028082E2LogK := by
  have hBridge1 : q11EdgeS003G028082E2LogArgument = N3.frac (11152304361491659446203923052819002108481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4939184032716864331321465855737940969921 : Int) * 11152304361491659446203923052819002108481 + (-1294974287168388371513111337765068422288 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082E2LogArgument.num = (11152304361491659446203923052819002108481 : Int) ∧ q11EdgeS003G028082E2LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (4939184032716864331321465855737940969921) (-1294974287168388371513111337765068422288) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 11152304361491659446203923052819002108481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11152304361491659446203923052819002108481 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11152304361491659446203923052819002108481 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21268099365402939468568803377556012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11152304361491659446203923052819002108481 : Int) * 2 * (21268099365402939468568803377556012500000 : Int) = (11152304361491659446203923052819002108481 : Int) * 42536198730805878937137606755112025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G028082E2LogArgument / pow2z (-1 : Int)) = N3.frac (11152304361491659446203923052819002108481) (21268099365402939468568803377556012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (21268099365402939468568803377556012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21268099365402939468568803377556012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (11152304361491659446203923052819002108481 : Int) * 3 ≤ (4 : Int) * 21268099365402939468568803377556012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51615484377136779535663444351767043674557 rfl
  have hBridge43 : (q11EdgeS003G028082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (21268099365402939468568803377556012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21268099365402939468568803377556012499999 rfl
  have hInt45 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt46 : (11152304361491659446203923052819002108481 : Int) * 3 < (2 : Int) * 21268099365402939468568803377556012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9079285646330900598525837596655018674556 rfl
  have hBridge47 : (q11EdgeS003G028082E2LogArgument / pow2z (-1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (133 : Int) - 134 = -1 := rfl
  have he : (Nat.log2 q11EdgeS003G028082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11152304361491659446203923052819002108481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS003G028082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS003G028082E2LogDown_exact : rdn (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK) = q11EdgeS003G028082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G028082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G028082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G028082E2LogArgument = N3.frac (11152304361491659446203923052819002108481) (42536198730805878937137606755112025000000) := rfl
  have hInt11 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11152304361491659446203923052819002108481 : Int) * 4 * (10634049682701469734284401688778006250000 : Int) = (11152304361491659446203923052819002108481 : Int) * 42536198730805878937137606755112025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK) = N3.frac (11152304361491659446203923052819002108481) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10634049682701469734284401688778006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1153096768195 : Int) * 10634049682701469734284401688778006250000 ≤ (11152304361491659446203923052819002108481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8948861563173161512953028129409226018256 rfl
  have hInt19 : (11152304361491659446203923052819002108481 : Int) * 1099511627776 < ((1153096768195 : Int)+1) * 10634049682701469734284401688778006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1685188119528308221331373559368780231743 rfl
  have hBridge20 : (rdn (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK)) = N3.frac (1153096768195) 1099511627776 := root129_rdn_cert (1153096768195 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G028082E2LogDown = N3.frac (1153096768195) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1153096768195 : Int) * 1099511627776 = (1153096768195 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK)) = q11EdgeS003G028082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G028082E2LogUp_exact : rup (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK) = q11EdgeS003G028082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G028082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G028082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G028082E2LogArgument = N3.frac (11152304361491659446203923052819002108481) (42536198730805878937137606755112025000000) := rfl
  have hInt18 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11152304361491659446203923052819002108481 : Int) * 4 * (10634049682701469734284401688778006250000 : Int) = (11152304361491659446203923052819002108481 : Int) * 42536198730805878937137606755112025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK) = N3.frac (11152304361491659446203923052819002108481) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10634049682701469734284401688778006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1153096768196 : Int)-1) * 10634049682701469734284401688778006250000 < (11152304361491659446203923052819002108481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8948861563173161512953028129409226018255 rfl
  have hInt26 : (11152304361491659446203923052819002108481 : Int) * 1099511627776 ≤ (1153096768196 : Int) * 10634049682701469734284401688778006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685188119528308221331373559368780231744 rfl
  have hBridge27 : (rup (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK)) = N3.frac (1153096768196) 1099511627776 := root129_rup_cert (1153096768196 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G028082E2LogUp = N3.frac (288274192049) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1153096768196 : Int) * 274877906944 = (288274192049 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G028082E2LogArgument / pow2z q11EdgeS003G028082E2LogK)) = q11EdgeS003G028082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G028082E2LogY_exact : logCoordinate q11EdgeS003G028082E2LogDown = q11EdgeS003G028082E2LogY := by
  have hBridge1 : q11EdgeS003G028082E2LogDown = N3.frac (1153096768195) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1153096768195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (53585140419 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082E2LogDown - (1 : Rat)) = N3.frac (53585140419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1153096768195 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2252608395971 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082E2LogDown + (1 : Rat)) = N3.frac (2252608395971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53585140419 : Int) * 1099511627776 * (2252608395971 : Int) = (53585140419 : Int) * 1099511627776 * (2252608395971 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082E2LogDown - (1 : Rat)) / (q11EdgeS003G028082E2LogDown + (1 : Rat))) = N3.frac (53585140419) (2252608395971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082E2LogDown = ((q11EdgeS003G028082E2LogDown - (1 : Rat)) / (q11EdgeS003G028082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082E2LogDown = N3.frac (53585140419) (2252608395971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt23 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53585140419 : Int) * 2252608395971 = (53585140419 : Int) * 2252608395971 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082E2LogDown = q11EdgeS003G028082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082E2LogH0 : Rat := ((1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892 : Rat) / 1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385)
def q11EdgeS003G028082E2LogH1 : Rat := ((255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361 : Rat) / 765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955)
def q11EdgeS003G028082E2LogH2 : Rat := ((10064228694963765901565238767387568795188261107844977405319811201584824837472 : Rat) / 50300803265265275037312414022945808051682852057136256334412122668507227738585)
def q11EdgeS003G028082E2LogH3 : Rat := ((283352251586746655677090365013787979418446252037991 : Rat) / 1982592774815051529524923622658024004676581952908637)
def q11EdgeS003G028082E2LogH4 : Rat := ((55842532747052972346821300 : Rat) / 502350213974305111374251259)
def q11EdgeS003G028082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082E2LogP1 : Rat := ((2871367273723947495561 : Rat) / 5074244585599041529032841)
def q11EdgeS003G028082E2LogP2 : Rat := ((8244750020612894821772436326635044114704721 : Rat) / 25747958114481188695128878216337974086708856531281)
def q11EdgeS003G028082E2LogP3 : Rat := ((23673705389222707721977749854260664619603172683293068180973243481 : Rat) / 130651437052637078018993283176482618316059355992561704764706812125992799321)
def q11EdgeS003G028082E2LogP4 : Rat := ((67975902902396329588508021741501479484715685186412387452324037555811194842621019687841 : Rat) / 662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961)
def q11EdgeS003G028082E2LogP5 : Rat := ((195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801 : Rat) / 3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201)
def q11EdgeS003G028082E2LogP6 : Rat := ((560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361 : Rat) / 17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041)
theorem q11EdgeS003G028082E2LogH6_exact : hsum (q11EdgeS003G028082E2LogY ^ 2) 6 0 = q11EdgeS003G028082E2LogH6 := by
  have hBridge1 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt2 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge6 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge8 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082E2LogH5_exact : hsum (q11EdgeS003G028082E2LogY ^ 2) 5 1 = q11EdgeS003G028082E2LogH5 := by
  have hBridge1 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt2 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge6 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge8 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2871367273723947495561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5074244585599041529032841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH6)) = q11EdgeS003G028082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 5 0 q11EdgeS003G028082E2LogH6 q11EdgeS003G028082E2LogH5 q11EdgeS003G028082E2LogH6_exact hBridge32
theorem q11EdgeS003G028082E2LogH4_exact : hsum (q11EdgeS003G028082E2LogY ^ 2) 4 2 = q11EdgeS003G028082E2LogH4 := by
  have hBridge1 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt2 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge6 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge8 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E2LogH4 = N3.frac (55842532747052972346821300) (502350213974305111374251259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55816690441589456819361251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2871367273723947495561 : Int) * (1 : Int) * (55816690441589456819361251 : Int) = (2871367273723947495561 : Int) * 5074244585599041529032841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH5) = N3.frac (2871367273723947495561) (55816690441589456819361251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55816690441589456819361251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502350213974305111374251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55816690441589456819361251 + (2871367273723947495561 : Int) * 9) * (502350213974305111374251259 : Int) = (55842532747052972346821300 : Int) * 9 * 55816690441589456819361251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH5)) = N3.frac (55842532747052972346821300) (502350213974305111374251259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502350213974305111374251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502350213974305111374251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55842532747052972346821300 : Int) * 502350213974305111374251259 = (55842532747052972346821300 : Int) * 502350213974305111374251259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH5)) = q11EdgeS003G028082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 4 1 q11EdgeS003G028082E2LogH5 q11EdgeS003G028082E2LogH4 q11EdgeS003G028082E2LogH5_exact hBridge32
theorem q11EdgeS003G028082E2LogH3_exact : hsum (q11EdgeS003G028082E2LogY ^ 2) 3 3 = q11EdgeS003G028082E2LogH3 := by
  have hBridge1 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt2 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge6 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge8 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E2LogH3 = N3.frac (283352251586746655677090365013787979418446252037991) (1982592774815051529524923622658024004676581952908637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E2LogH4 = N3.frac (55842532747052972346821300) (502350213974305111374251259) := rfl
  have hInt19 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502350213974305111374251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283227539259293075646417660379717714953797421844091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2871367273723947495561 : Int) * (55842532747052972346821300 : Int) * (283227539259293075646417660379717714953797421844091 : Int) = (17816046779082861524672090581466352092690027700 : Int) * 5074244585599041529032841 * 502350213974305111374251259 := rfl
  have hBridge23 : ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH4) = N3.frac (17816046779082861524672090581466352092690027700) (283227539259293075646417660379717714953797421844091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283227539259293075646417660379717714953797421844091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1982592774815051529524923622658024004676581952908637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283227539259293075646417660379717714953797421844091 + (17816046779082861524672090581466352092690027700 : Int) * 7) * (1982592774815051529524923622658024004676581952908637 : Int) = (283352251586746655677090365013787979418446252037991 : Int) * 7 * 283227539259293075646417660379717714953797421844091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH4)) = N3.frac (283352251586746655677090365013787979418446252037991) (1982592774815051529524923622658024004676581952908637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1982592774815051529524923622658024004676581952908637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1982592774815051529524923622658024004676581952908637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283352251586746655677090365013787979418446252037991 : Int) * 1982592774815051529524923622658024004676581952908637 = (283352251586746655677090365013787979418446252037991 : Int) * 1982592774815051529524923622658024004676581952908637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH4)) = q11EdgeS003G028082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 3 2 q11EdgeS003G028082E2LogH4 q11EdgeS003G028082E2LogH3 q11EdgeS003G028082E2LogH4_exact hBridge32
theorem q11EdgeS003G028082E2LogH2_exact : hsum (q11EdgeS003G028082E2LogY ^ 2) 2 4 = q11EdgeS003G028082E2LogH2 := by
  have hBridge1 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt2 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge6 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge8 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E2LogH2 = N3.frac (10064228694963765901565238767387568795188261107844977405319811201584824837472) (50300803265265275037312414022945808051682852057136256334412122668507227738585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E2LogH3 = N3.frac (283352251586746655677090365013787979418446252037991) (1982592774815051529524923622658024004676581952908637) := rfl
  have hInt19 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1982592774815051529524923622658024004676581952908637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10060160653053055007462482804589161610336570411427251266882424533701445547717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2871367273723947495561 : Int) * (283352251586746655677090365013787979418446252037991 : Int) * (10060160653053055007462482804589161610336570411427251266882424533701445547717 : Int) = (813608382142178820551192559681436970338139283545227687477333576675857951 : Int) * 5074244585599041529032841 * 1982592774815051529524923622658024004676581952908637 := rfl
  have hBridge23 : ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH3) = N3.frac (813608382142178820551192559681436970338139283545227687477333576675857951) (10060160653053055007462482804589161610336570411427251266882424533701445547717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10060160653053055007462482804589161610336570411427251266882424533701445547717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50300803265265275037312414022945808051682852057136256334412122668507227738585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10060160653053055007462482804589161610336570411427251266882424533701445547717 + (813608382142178820551192559681436970338139283545227687477333576675857951 : Int) * 5) * (50300803265265275037312414022945808051682852057136256334412122668507227738585 : Int) = (10064228694963765901565238767387568795188261107844977405319811201584824837472 : Int) * 5 * 10060160653053055007462482804589161610336570411427251266882424533701445547717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH3)) = N3.frac (10064228694963765901565238767387568795188261107844977405319811201584824837472) (50300803265265275037312414022945808051682852057136256334412122668507227738585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50300803265265275037312414022945808051682852057136256334412122668507227738585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50300803265265275037312414022945808051682852057136256334412122668507227738585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10064228694963765901565238767387568795188261107844977405319811201584824837472 : Int) * 50300803265265275037312414022945808051682852057136256334412122668507227738585 = (10064228694963765901565238767387568795188261107844977405319811201584824837472 : Int) * 50300803265265275037312414022945808051682852057136256334412122668507227738585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH3)) = q11EdgeS003G028082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 2 3 q11EdgeS003G028082E2LogH3 q11EdgeS003G028082E2LogH2 q11EdgeS003G028082E2LogH3_exact hBridge32
theorem q11EdgeS003G028082E2LogH1_exact : hsum (q11EdgeS003G028082E2LogY ^ 2) 1 5 = q11EdgeS003G028082E2LogH1 := by
  have hBridge1 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt2 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge6 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge8 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E2LogH1 = N3.frac (255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361) (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E2LogH2 = N3.frac (10064228694963765901565238767387568795188261107844977405319811201584824837472) (50300803265265275037312414022945808051682852057136256334412122668507227738585) := rfl
  have hInt19 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50300803265265275037312414022945808051682852057136256334412122668507227738585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255238578620054910546222821438202569699187987116627929313675677509339135459633290184854616562627869985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2871367273723947495561 : Int) * (10064228694963765901565238767387568795188261107844977405319811201584824837472 : Int) * (255238578620054910546222821438202569699187987116627929313675677509339135459633290184854616562627869985 : Int) = (28898096909992430489059935809186768601044829890765927455590672705183381089399332909046723266461792 : Int) * 5074244585599041529032841 * 50300803265265275037312414022945808051682852057136256334412122668507227738585 := rfl
  have hBridge23 : ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH2) = N3.frac (28898096909992430489059935809186768601044829890765927455590672705183381089399332909046723266461792) (255238578620054910546222821438202569699187987116627929313675677509339135459633290184854616562627869985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255238578620054910546222821438202569699187987116627929313675677509339135459633290184854616562627869985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255238578620054910546222821438202569699187987116627929313675677509339135459633290184854616562627869985 + (28898096909992430489059935809186768601044829890765927455590672705183381089399332909046723266461792 : Int) * 3) * (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 : Int) = (255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361 : Int) * 3 * 255238578620054910546222821438202569699187987116627929313675677509339135459633290184854616562627869985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH2)) = N3.frac (255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361) (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361 : Int) * 765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 = (255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361 : Int) * 765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH2)) = q11EdgeS003G028082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 1 4 q11EdgeS003G028082E2LogH2 q11EdgeS003G028082E2LogH1 q11EdgeS003G028082E2LogH2_exact hBridge32
theorem q11EdgeS003G028082E2LogH0_exact : hsum (q11EdgeS003G028082E2LogY ^ 2) 0 6 = q11EdgeS003G028082E2LogH0 := by
  have hBridge1 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt2 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge6 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge8 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082E2LogH0 = N3.frac (1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892) (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082E2LogH1 = N3.frac (255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361) (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955) := rfl
  have hInt19 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2871367273723947495561 : Int) * (255325272910784887837690001245630130004991121606300227096042449527454685602901488183581756732427255361 : Int) * (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) = (244377544263554422519103453877644518208110578749443275204321854079044394126873391522156015975614295560639554289404320317507 : Int) * 5074244585599041529032841 * 765715735860164731638668464314607709097563961349883787941027032528017406378899870554563849687883609955 := rfl
  have hBridge23 : ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH1) = N3.frac (244377544263554422519103453877644518208110578749443275204321854079044394126873391522156015975614295560639554289404320317507) (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 + (244377544263554422519103453877644518208110578749443275204321854079044394126873391522156015975614295560639554289404320317507 : Int) * 1) * (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) = (1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892 : Int) * 1 * 1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH1)) = N3.frac (1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892) (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892 : Int) * 1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 = (1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892 : Int) * 1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082E2LogY ^ 2) * q11EdgeS003G028082E2LogH1)) = q11EdgeS003G028082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 0 5 q11EdgeS003G028082E2LogH1 q11EdgeS003G028082E2LogH0 q11EdgeS003G028082E2LogH1_exact hBridge32
theorem q11EdgeS003G028082E2LogP0_exact : (q11EdgeS003G028082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082E2LogP0 := by
  have hBridge1 : q11EdgeS003G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082E2LogP1_exact : (q11EdgeS003G028082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082E2LogP1 := by
  have hBridge1 : q11EdgeS003G028082E2LogP1 = N3.frac (2871367273723947495561) (5074244585599041529032841) := rfl
  have hBridge2 : q11EdgeS003G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt4 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge8 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge10 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2871367273723947495561 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 1 * 5074244585599041529032841 := rfl
  have hBridge15 : (q11EdgeS003G028082E2LogP0 * (q11EdgeS003G028082E2LogY ^ 2)) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2871367273723947495561 : Int) * 5074244585599041529032841 = (2871367273723947495561 : Int) * 5074244585599041529032841 := rfl
  have hBridge19 : (q11EdgeS003G028082E2LogP0 * (q11EdgeS003G028082E2LogY ^ 2)) = q11EdgeS003G028082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 0 q11EdgeS003G028082E2LogP0 q11EdgeS003G028082E2LogP1 q11EdgeS003G028082E2LogP0_exact hBridge19
theorem q11EdgeS003G028082E2LogP2_exact : (q11EdgeS003G028082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082E2LogP2 := by
  have hBridge1 : q11EdgeS003G028082E2LogP2 = N3.frac (8244750020612894821772436326635044114704721) (25747958114481188695128878216337974086708856531281) := rfl
  have hBridge2 : q11EdgeS003G028082E2LogP1 = N3.frac (2871367273723947495561) (5074244585599041529032841) := rfl
  have hBridge3 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt4 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge8 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge10 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge9.trans hBridge8
  have hInt11 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25747958114481188695128878216337974086708856531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2871367273723947495561 : Int) * (2871367273723947495561 : Int) * (25747958114481188695128878216337974086708856531281 : Int) = (8244750020612894821772436326635044114704721 : Int) * 5074244585599041529032841 * 5074244585599041529032841 := rfl
  have hBridge15 : (q11EdgeS003G028082E2LogP1 * (q11EdgeS003G028082E2LogY ^ 2)) = N3.frac (8244750020612894821772436326635044114704721) (25747958114481188695128878216337974086708856531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25747958114481188695128878216337974086708856531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25747958114481188695128878216337974086708856531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8244750020612894821772436326635044114704721 : Int) * 25747958114481188695128878216337974086708856531281 = (8244750020612894821772436326635044114704721 : Int) * 25747958114481188695128878216337974086708856531281 := rfl
  have hBridge19 : (q11EdgeS003G028082E2LogP1 * (q11EdgeS003G028082E2LogY ^ 2)) = q11EdgeS003G028082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 1 q11EdgeS003G028082E2LogP1 q11EdgeS003G028082E2LogP2 q11EdgeS003G028082E2LogP1_exact hBridge19
theorem q11EdgeS003G028082E2LogP3_exact : (q11EdgeS003G028082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082E2LogP3 := by
  have hBridge1 : q11EdgeS003G028082E2LogP3 = N3.frac (23673705389222707721977749854260664619603172683293068180973243481) (130651437052637078018993283176482618316059355992561704764706812125992799321) := rfl
  have hBridge2 : q11EdgeS003G028082E2LogP2 = N3.frac (8244750020612894821772436326635044114704721) (25747958114481188695128878216337974086708856531281) := rfl
  have hBridge3 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt4 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge8 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge10 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge9.trans hBridge8
  have hInt11 : (25747958114481188695128878216337974086708856531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130651437052637078018993283176482618316059355992561704764706812125992799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8244750020612894821772436326635044114704721 : Int) * (2871367273723947495561 : Int) * (130651437052637078018993283176482618316059355992561704764706812125992799321 : Int) = (23673705389222707721977749854260664619603172683293068180973243481 : Int) * 25747958114481188695128878216337974086708856531281 * 5074244585599041529032841 := rfl
  have hBridge15 : (q11EdgeS003G028082E2LogP2 * (q11EdgeS003G028082E2LogY ^ 2)) = N3.frac (23673705389222707721977749854260664619603172683293068180973243481) (130651437052637078018993283176482618316059355992561704764706812125992799321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130651437052637078018993283176482618316059355992561704764706812125992799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130651437052637078018993283176482618316059355992561704764706812125992799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23673705389222707721977749854260664619603172683293068180973243481 : Int) * 130651437052637078018993283176482618316059355992561704764706812125992799321 = (23673705389222707721977749854260664619603172683293068180973243481 : Int) * 130651437052637078018993283176482618316059355992561704764706812125992799321 := rfl
  have hBridge19 : (q11EdgeS003G028082E2LogP2 * (q11EdgeS003G028082E2LogY ^ 2)) = q11EdgeS003G028082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 2 q11EdgeS003G028082E2LogP2 q11EdgeS003G028082E2LogP3 q11EdgeS003G028082E2LogP2_exact hBridge19
theorem q11EdgeS003G028082E2LogP4_exact : (q11EdgeS003G028082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082E2LogP4 := by
  have hBridge1 : q11EdgeS003G028082E2LogP4 = N3.frac (67975902902396329588508021741501479484715685186412387452324037555811194842621019687841) (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961) := rfl
  have hBridge2 : q11EdgeS003G028082E2LogP3 = N3.frac (23673705389222707721977749854260664619603172683293068180973243481) (130651437052637078018993283176482618316059355992561704764706812125992799321) := rfl
  have hBridge3 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt4 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge8 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge10 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge9.trans hBridge8
  have hInt11 : (130651437052637078018993283176482618316059355992561704764706812125992799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23673705389222707721977749854260664619603172683293068180973243481 : Int) * (2871367273723947495561 : Int) * (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 : Int) = (67975902902396329588508021741501479484715685186412387452324037555811194842621019687841 : Int) * 130651437052637078018993283176482618316059355992561704764706812125992799321 * 5074244585599041529032841 := rfl
  have hBridge15 : (q11EdgeS003G028082E2LogP3 * (q11EdgeS003G028082E2LogY ^ 2)) = N3.frac (67975902902396329588508021741501479484715685186412387452324037555811194842621019687841) (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67975902902396329588508021741501479484715685186412387452324037555811194842621019687841 : Int) * 662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 = (67975902902396329588508021741501479484715685186412387452324037555811194842621019687841 : Int) * 662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 := rfl
  have hBridge19 : (q11EdgeS003G028082E2LogP3 * (q11EdgeS003G028082E2LogY ^ 2)) = q11EdgeS003G028082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 3 q11EdgeS003G028082E2LogP3 q11EdgeS003G028082E2LogP4 q11EdgeS003G028082E2LogP3_exact hBridge19
theorem q11EdgeS003G028082E2LogP5_exact : (q11EdgeS003G028082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082E2LogP5 := by
  have hBridge1 : q11EdgeS003G028082E2LogP5 = N3.frac (195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801) (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201) := rfl
  have hBridge2 : q11EdgeS003G028082E2LogP4 = N3.frac (67975902902396329588508021741501479484715685186412387452324037555811194842621019687841) (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961) := rfl
  have hBridge3 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt4 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge8 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge10 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge9.trans hBridge8
  have hInt11 : (662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67975902902396329588508021741501479484715685186412387452324037555811194842621019687841 : Int) * (2871367273723947495561 : Int) * (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 : Int) = (195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801 : Int) * 662957347065077689730448886852474207010877888614617998217339422102179572622424130350271731331500961 * 5074244585599041529032841 := rfl
  have hBridge15 : (q11EdgeS003G028082E2LogP4 * (q11EdgeS003G028082E2LogY ^ 2)) = N3.frac (195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801) (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801 : Int) * 3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 = (195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801 : Int) * 3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 := rfl
  have hBridge19 : (q11EdgeS003G028082E2LogP4 * (q11EdgeS003G028082E2LogY ^ 2)) = q11EdgeS003G028082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 4 q11EdgeS003G028082E2LogP4 q11EdgeS003G028082E2LogP5 q11EdgeS003G028082E2LogP4_exact hBridge19
theorem q11EdgeS003G028082E2LogP6_exact : (q11EdgeS003G028082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082E2LogP6 := by
  have hBridge1 : q11EdgeS003G028082E2LogP6 = N3.frac (560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361) (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041) := rfl
  have hBridge2 : q11EdgeS003G028082E2LogP5 = N3.frac (195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801) (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201) := rfl
  have hBridge3 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hInt4 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge8 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge10 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge9.trans hBridge8
  have hInt11 : (3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195183782995777518720451024357558918099812055962771574681236444551635944115697603741637810171661565953173801 : Int) * (2871367273723947495561 : Int) * (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 : Int) = (560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361 : Int) * 3364007728828075092588460357725324854222007980692939444758310913852040964484471582380761656063458705643679000471067192060201 * 5074244585599041529032841 := rfl
  have hBridge15 : (q11EdgeS003G028082E2LogP5 * (q11EdgeS003G028082E2LogY ^ 2)) = N3.frac (560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361) (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361 : Int) * 17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 = (560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361 : Int) * 17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 := rfl
  have hBridge19 : (q11EdgeS003G028082E2LogP5 * (q11EdgeS003G028082E2LogY ^ 2)) = q11EdgeS003G028082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2LogY ^ 2) 5 q11EdgeS003G028082E2LogP5 q11EdgeS003G028082E2LogP6 q11EdgeS003G028082E2LogP5_exact hBridge19
def q11EdgeS003G028082E2LogPositive : QI := ⟨((-45997701385 : Rat) / 34359738368), ((-735963222159 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082E2LogPositive_exact : logPos q11EdgeS003G028082E2LogArgument q11EdgeS003G028082E2LogK = q11EdgeS003G028082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082E2LogArgument q11EdgeS003G028082E2LogK q11EdgeS003G028082E2LogDown q11EdgeS003G028082E2LogUp q11EdgeS003G028082E2LogY q11EdgeS003G028082E2LogH0 q11EdgeS003G028082E2LogP6 q11EdgeS003G028082E2LogPositive
    q11EdgeS003G028082E2LogDown_exact q11EdgeS003G028082E2LogUp_exact q11EdgeS003G028082E2LogY_exact q11EdgeS003G028082E2LogH0_exact q11EdgeS003G028082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E2LogDown = N3.frac (1153096768195) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082E2LogUp = N3.frac (288274192049) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G028082E2LogY = N3.frac (53585140419) (2252608395971) := rfl
  have hBridge7 : q11EdgeS003G028082E2LogH0 = N3.frac (1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892) (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385) := rfl
  have hBridge8 : q11EdgeS003G028082E2LogP6 = N3.frac (560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361) (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1153096768195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153096768194 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2252608395971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2252608395970 rfl
  have hInt15 : (0 : Int) * 2252608395971 ≤ (53585140419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53585140419 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G028082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53585140419 : Int) * (1295387353143072465069076341178127713393681183145531129507154023687114815720648432608115393600407215968377054735650273263494892 : Int) * (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 : Int) = (69413513215168279037818928276660725413715793226171341686976522624334899521366254939038121765033274643246343541547468818100095174509239748 : Int) * 2252608395971 * 1295142975598808910646557237724250068875473072566781686231949701833035771326521559216593237584431601672816415181360868943177385 := rfl
  have hBridge21 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0) = N3.frac (69413513215168279037818928276660725413715793226171341686976522624334899521366254939038121765033274643246343541547468818100095174509239748) (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (69413513215168279037818928276660725413715793226171341686976522624334899521366254939038121765033274643246343541547468818100095174509239748 : Int) * (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 : Int) = (138827026430336558075637856553321450827431586452342683373953045248669799042732509878076243530066549286492687083094937636200190349018479496 : Int) * 1 * 2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) = N3.frac (138827026430336558075637856553321450827431586452342683373953045248669799042732509878076243530066549286492687083094937636200190349018479496) (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38451570301157381382407914917295778887004164544603630997742504806546502395579945522476250590799630746665438801706547973938333865497090331015405443512045536465811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53585140419 : Int) * (560444326855712275316962739655237839957099472680206456853420592203248009476307910236248190601463208079993024838294272033308997361 : Int) * (38451570301157381382407914917295778887004164544603630997742504806546502395579945522476250590799630746665438801706547973938333865497090331015405443512045536465811 : Int) = (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259 : Int) * 2252608395971 * 17069798003919188768095833463088343233465301573160843685039771676946486784830128831339188672236693207353340125222455593462053791309534784741778061041 := rfl
  have hBridge31 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) = N3.frac (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259) (38451570301157381382407914917295778887004164544603630997742504806546502395579945522476250590799630746665438801706547973938333865497090331015405443512045536465811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2252608395971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53585140419 : Int) * (53585140419 : Int) * (5074244585599041529032841 : Int) = (2871367273723947495561 : Int) * 2252608395971 * 2252608395971 := rfl
  have hBridge36 : (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) = N3.frac (2871367273723947495561) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G028082E2LogY ^ 2) = (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogY) := pow_two q11EdgeS003G028082E2LogY
  have hBridge38 : (q11EdgeS003G028082E2LogY ^ 2) = N3.frac (2871367273723947495561) (5074244585599041529032841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5074244585599041529032841 - (2871367273723947495561 : Int) * 1) * (5074244585599041529032841 : Int) = (5071373218325317581537280 : Int) * 1 * 5074244585599041529032841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2)) = N3.frac (5071373218325317581537280) (5074244585599041529032841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38451570301157381382407914917295778887004164544603630997742504806546502395579945522476250590799630746665438801706547973938333865497090331015405443512045536465811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5074244585599041529032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38429811677046240973616101070145478865086744811442779101591958801352017339658519860845138663541502922531731317459760700163215355365205163081718440684975690874880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5071373218325317581537280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259 : Int) * 5074244585599041529032841 * (38429811677046240973616101070145478865086744811442779101591958801352017339658519860845138663541502922531731317459760700163215355365205163081718440684975690874880 : Int) = (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259 : Int) * 38451570301157381382407914917295778887004164544603630997742504806546502395579945522476250590799630746665438801706547973938333865497090331015405443512045536465811 * (5071373218325317581537280 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))) = N3.frac (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259) (38429811677046240973616101070145478865086744811442779101591958801352017339658519860845138663541502922531731317459760700163215355365205163081718440684975690874880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38429811677046240973616101070145478865086744811442779101591958801352017339658519860845138663541502922531731317459760700163215355365205163081718440684975690874880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259 : Int) * (19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 : Int) = (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259 : Int) * 1 * 38429811677046240973616101070145478865086744811442779101591958801352017339658519860845138663541502922531731317459760700163215355365205163081718440684975690874880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2)))) = N3.frac (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259) (19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G028082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G028082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G028082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G028082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288274192049 : Int) * 1099511627776 - (1153096768195 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G028082E2LogUp - q11EdgeS003G028082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153096768195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1153096768195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1153096768195 : Int) = (1 : Int) * 1099511627776 * (1153096768195 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G028082E2LogUp - q11EdgeS003G028082E2LogDown) / q11EdgeS003G028082E2LogDown) = N3.frac (1) (1153096768195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((138827026430336558075637856553321450827431586452342683373953045248669799042732509878076243530066549286492687083094937636200190349018479496 : Int) * 19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 - (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259 : Int) * 2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835) * (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 : Int) = (14080873276370996716365926742364711627012544418074367548117677043055879734040904142604160853368658232740316518596351932420140011917774309682765269513547961104629 : Int) * 2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 * 19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) = N3.frac (14080873276370996716365926742364711627012544418074367548117677043055879734040904142604160853368658232740316518596351932420140011917774309682765269513547961104629) (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G028082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14080873276370996716365926742364711627012544418074367548117677043055879734040904142604160853368658232740316518596351932420140011917774309682765269513547961104629 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576) * (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 : Int) = (-188892778000784249890610900975209041562822687943883697412373241203325039169753216598170598273658105714944852601717386195352751352610101419728098704318994124972754940084839921543 : Int) * 295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) + ((q11EdgeS003G028082E2LogK : Rat) * L2.hi)) = N3.frac (-188892778000784249890610900975209041562822687943883697412373241203325039169753216598170598273658105714944852601717386195352751352610101419728098704318994124972754940084839921543) (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1479547749566280277484219891200600936305839675240546995411290413852052667576853014642537838546347862517471655722200786956283791181560398778646159966371564098682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((138827026430336558075637856553321450827431586452342683373953045248669799042732509878076243530066549286492687083094937636200190349018479496 : Int) * 19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 + (30031487951595275025121436137016859302943424179519717272401007333677181175670202023689806757114082071828641620500553335348247268805285434259 : Int) * 2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835) * (1479547749566280277484219891200600936305839675240546995411290413852052667576853014642537838546347862517471655722200786956283791181560398778646159966371564098682880 : Int) = (70404366381854983586454482856369230488931423255472434073241672538925435130154275842407090167896502275349812833577328301162310869145956762057456426963753762399031 : Int) * 2917449940816740933429683163783463478058465669738460978000690832898066427305300484397839984282232180925965385355643680046997559168972315835 * 19214905838523120486808050535072739432543372405721389550795979400676008669829259930422569331770751461265865658729880350081607677682602581540859220342487845437440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) = N3.frac (70404366381854983586454482856369230488931423255472434073241672538925435130154275842407090167896502275349812833577328301162310869145956762057456426963753762399031) (1479547749566280277484219891200600936305839675240546995411290413852052667576853014642537838546347862517471655722200786956283791181560398778646159966371564098682880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1479547749566280277484219891200600936305839675240546995411290413852052667576853014642537838546347862517471655722200786956283791181560398778646159966371564098682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153096768195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((70404366381854983586454482856369230488931423255472434073241672538925435130154275842407090167896502275349812833577328301162310869145956762057456426963753762399031 : Int) * 1153096768195 + (1 : Int) * 1479547749566280277484219891200600936305839675240546995411290413852052667576853014642537838546347862517471655722200786956283791181560398778646159966371564098682880) * (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 : Int) = (14080873276627618327961489346203970944974084454258575618538826448114254746329437106798972250292346081653685395535039959416191365454529049888561335378096450930443 : Int) * 1479547749566280277484219891200600936305839675240546995411290413852052667576853014642537838546347862517471655722200786956283791181560398778646159966371564098682880 * 1153096768195 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) + ((q11EdgeS003G028082E2LogUp - q11EdgeS003G028082E2LogDown) / q11EdgeS003G028082E2LogDown)) = N3.frac (14080873276627618327961489346203970944974084454258575618538826448114254746329437106798972250292346081653685395535039959416191365454529049888561335378096450930443) (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G028082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14080873276627618327961489346203970944974084454258575618538826448114254746329437106798972250292346081653685395535039959416191365454529049888561335378096450930443 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576) * (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 : Int) = (-188892778000661883170321965455196295024204968297113006282238904123726329200016617090964810393735987978714772944946094857384382814790413073347717319308669337195201160489203255417 : Int) * 295909549913256055496843978240120187261167935048109399082258082770410533515370602928507567709269572503494331144440157391256758236312079755729231993274312819736576 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) + ((q11EdgeS003G028082E2LogUp - q11EdgeS003G028082E2LogDown) / q11EdgeS003G028082E2LogDown)) + ((q11EdgeS003G028082E2LogK : Rat) * L2.lo)) = N3.frac (-188892778000661883170321965455196295024204968297113006282238904123726329200016617090964810393735987978714772944946094857384382814790413073347717319308669337195201160489203255417) (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1471926444320 : Int) * 141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 ≤ (-188892778000784249890610900975209041562822687943883697412373241203325039169753216598170598273658105714944852601717386195352751352610101419728098704318994124972754940084839921543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41936320475455122674129714911114895856729259556065136456790336579923499450170213832724726268738898013396186403277858933565203018748011983025806710122496336172306323867940421632 rfl
  have hInt114 : (-188892778000784249890610900975209041562822687943883697412373241203325039169753216598170598273658105714944852601717386195352751352610101419728098704318994124972754940084839921543 : Int) * 1099511627776 < ((-1471926444320 : Int)+1) * 141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99164348390347668681405781915114288895338275390428679481328637519431498907302493404760953219094874885990377443520159231668770597047161545516345691455602351827693676132059578367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) + ((q11EdgeS003G028082E2LogK : Rat) * L2.hi))) = N3.frac (-1471926444320) 1099511627776 := root129_rdn_cert (-1471926444320 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1471926444318 : Int)-1) * 141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 < (-188892778000661883170321965455196295024204968297113006282238904123726329200016617090964810393735987978714772944946094857384382814790413073347717319308669337195201160489203255417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35379283420150309970114189028964284922720070912101328458923042175376723223532779856978747048360218184755542111609684585521781112663692758875228284284303246751912163136040337407 rfl
  have hInt118 : (-188892778000661883170321965455196295024204968297113006282238904123726329200016617090964810393735987978714772944946094857384382814790413073347717319308669337195201160489203255417 : Int) * 1099511627776 ≤ (-1471926444318 : Int) * 141100668865802791355535496826229184752067534946493815938118974099354998357472707237485679487833772899386563846798018165233973615795173528542152401578098688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105721385445652481385421307797264899829347464034392487479195931923978275133939927380506932439473554714631021735188333579712192503131480769666924117293795441248087836863959662592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) + ((q11EdgeS003G028082E2LogUp - q11EdgeS003G028082E2LogDown) / q11EdgeS003G028082E2LogDown)) + ((q11EdgeS003G028082E2LogK : Rat) * L2.lo))) = N3.frac (-1471926444318) 1099511627776 := root129_rup_cert (-1471926444318 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G028082E2LogPositive.lo = N3.frac (-45997701385) (34359738368) := rfl
  have hBridge121 : q11EdgeS003G028082E2LogPositive.hi = N3.frac (-735963222159) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1471926444320 : Int) * 34359738368 = (-45997701385 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) + ((q11EdgeS003G028082E2LogK : Rat) * L2.hi))) = q11EdgeS003G028082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1471926444318 : Int) * 549755813888 = (-735963222159 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082E2LogY * q11EdgeS003G028082E2LogP6) / ((1 : Rat) - (q11EdgeS003G028082E2LogY ^ 2))))) + ((q11EdgeS003G028082E2LogUp - q11EdgeS003G028082E2LogDown) / q11EdgeS003G028082E2LogDown)) + ((q11EdgeS003G028082E2LogK : Rat) * L2.lo))) = q11EdgeS003G028082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G028082E2LogValue : QI := ⟨((-45997701385 : Rat) / 34359738368), ((-735963222159 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082E2LogValue_exact : logI q11EdgeS003G028082E2LogArgument = q11EdgeS003G028082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082E2LogArgument q11EdgeS003G028082E2LogK q11EdgeS003G028082E2LogPositive q11EdgeS003G028082E2LogValue q11EdgeS003G028082E2LogK_exact q11EdgeS003G028082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E2LogArgument = N3.frac (11152304361491659446203923052819002108481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (11152304361491659446203923052819002108481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11152304361491659446203923052819002108480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082E2LogPositive.lo = N3.frac (-45997701385) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G028082E2LogPositive.hi = N3.frac (-735963222159) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G028082E2LogValue.lo = N3.frac (-45997701385) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G028082E2LogValue.hi = N3.frac (-735963222159) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-45997701385 : Int) * 34359738368 = (-45997701385 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G028082E2LogPositive.lo = q11EdgeS003G028082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-735963222159 : Int) * 549755813888 = (-735963222159 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G028082E2LogPositive.hi = q11EdgeS003G028082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082E2AtanMagnitude : Rat := ((67856177951902577441 : Rat) / 80918746130000000000)
def q11EdgeS003G028082E2AtanReduced : Rat := ((67856177951902577441 : Rat) / 80918746130000000000)
def q11EdgeS003G028082E2AtanRatio : Rat := ((28668473417610309764 : Rat) / 527243518375707732323)
def q11EdgeS003G028082E2AtanDown : Rat := ((14946281355 : Rat) / 274877906944)
def q11EdgeS003G028082E2AtanUp : Rat := ((59785125421 : Rat) / 1099511627776)
def q11EdgeS003G028082E2AtanIndex : Nat := 3
theorem q11EdgeS003G028082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082E2AtanArgument = q11EdgeS003G028082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082E2AtanArgument = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (67856177951902577441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67856177951902577441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082E2AtanMagnitude = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (67856177951902577441 : Int) * 80918746130000000000 = (67856177951902577441 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082E2AtanArgument = q11EdgeS003G028082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082E2AtanMagnitude = q11EdgeS003G028082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G028082E2AtanMagnitude = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (67856177951902577441 : Int) * 1 ≤ (1 : Int) * 80918746130000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13062568178097422559 rfl
  have hBridge6 : q11EdgeS003G028082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082E2AtanReduced = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (67856177951902577441 : Int) * 80918746130000000000 = (67856177951902577441 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082E2AtanMagnitude = q11EdgeS003G028082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082E2AtanIndex_exact : atIdx q11EdgeS003G028082E2AtanReduced = q11EdgeS003G028082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G028082E2AtanReduced = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt12 : (1 : Int) * 80918746130000000000 ≤ (67856177951902577441 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461930677485220619528 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt24 : (3 : Int) * 80918746130000000000 ≤ (67856177951902577441 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300093185225220619528 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt36 : (5 : Int) * 80918746130000000000 ≤ (67856177951902577441 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138255692965220619528 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G028082E2AtanIndex]
theorem q11EdgeS003G028082E2AtanRatio_exact : (q11EdgeS003G028082E2AtanReduced - (q11EdgeS003G028082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082E2AtanReduced * ((q11EdgeS003G028082E2AtanIndex : Rat) / 4)) = q11EdgeS003G028082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G028082E2AtanReduced = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G028082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G028082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G028082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67856177951902577441 : Int) * 4 - (3 : Int) * 80918746130000000000) * (80918746130000000000 : Int) = (7167118354402577441 : Int) * 80918746130000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082E2AtanReduced - ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (7167118354402577441) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323674984520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67856177951902577441 : Int) * (3 : Int) * (323674984520000000000 : Int) = (203568533855707732323 : Int) * 80918746130000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082E2AtanReduced * ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (203568533855707732323) (323674984520000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (323674984520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323674984520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 323674984520000000000 + (203568533855707732323 : Int) * 1) * (323674984520000000000 : Int) = (527243518375707732323 : Int) * 1 * 323674984520000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082E2AtanReduced * ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (527243518375707732323) (323674984520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (323674984520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527243518375707732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (527243518375707732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7167118354402577441 : Int) * 323674984520000000000 * (527243518375707732323 : Int) = (28668473417610309764 : Int) * 80918746130000000000 * (527243518375707732323 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082E2AtanReduced - ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082E2AtanReduced * ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (28668473417610309764) (527243518375707732323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082E2AtanRatio = N3.frac (28668473417610309764) (527243518375707732323) := rfl
  have hInt35 : (527243518375707732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (527243518375707732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (28668473417610309764 : Int) * 527243518375707732323 = (28668473417610309764 : Int) * 527243518375707732323 := rfl
  have hBridge38 : ((q11EdgeS003G028082E2AtanReduced - ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082E2AtanReduced * ((q11EdgeS003G028082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082E2AtanDown_exact : rdn q11EdgeS003G028082E2AtanRatio = q11EdgeS003G028082E2AtanDown := by
  have hBridge1 : q11EdgeS003G028082E2AtanRatio = N3.frac (28668473417610309764) (527243518375707732323) := rfl
  have hInt2 : 0 < (527243518375707732323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59785125420 : Int) * 527243518375707732323 ≤ (28668473417610309764 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275936054460883454204 rfl
  have hInt4 : (28668473417610309764 : Int) * 1099511627776 < ((59785125420 : Int)+1) * 527243518375707732323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251307463914824278118 rfl
  have hBridge5 : (rdn q11EdgeS003G028082E2AtanRatio) = N3.frac (59785125420) 1099511627776 := root129_rdn_cert (59785125420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59785125420 : Int) * 274877906944 = (14946281355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082E2AtanRatio) = q11EdgeS003G028082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082E2AtanUp_exact : rup q11EdgeS003G028082E2AtanRatio = q11EdgeS003G028082E2AtanUp := by
  have hBridge1 : q11EdgeS003G028082E2AtanRatio = N3.frac (28668473417610309764) (527243518375707732323) := rfl
  have hInt2 : 0 < (527243518375707732323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59785125421 : Int)-1) * 527243518375707732323 < (28668473417610309764 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275936054460883454203 rfl
  have hInt4 : (28668473417610309764 : Int) * 1099511627776 ≤ (59785125421 : Int) * 527243518375707732323 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251307463914824278119 rfl
  have hBridge5 : (rup q11EdgeS003G028082E2AtanRatio) = N3.frac (59785125421) 1099511627776 := root129_rup_cert (59785125421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082E2AtanUp = N3.frac (59785125421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59785125421 : Int) * 1099511627776 = (59785125421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082E2AtanRatio) = q11EdgeS003G028082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082E2AtanH0 : Rat := ((189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS003G028082E2AtanH1 : Rat := ((2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477 : Rat) / (231 * 2 ^ 304))
def q11EdgeS003G028082E2AtanH2 : Rat := ((33144671556192369539938271013176955898418933509350169474399913178875237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G028082E2AtanH3 : Rat := ((62654838827378488820342809932792754185585452631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G028082E2AtanH4 : Rat := ((829125979047972171886271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G028082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082E2AtanP1 : Rat := ((223391326342820636025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G028082E2AtanP2 : Rat := ((49903684685204589041102226784585527800625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G028082E2AtanP3 : Rat := ((11148050311221758650949784065280687669126883685370581892515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G028082E2AtanP4 : Rat := ((2490377745160323043219385917294374324194039275602154111805593816685304749750390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G028082E2AtanP5 : Rat := ((556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G028082E2AtanP6 : Rat := ((124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G028082E2AtanH6_exact : hsum (-q11EdgeS003G028082E2AtanDown ^ 2) 6 0 = q11EdgeS003G028082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge8 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (-223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082E2AtanH5_exact : hsum (-q11EdgeS003G028082E2AtanDown ^ 2) 5 1 = q11EdgeS003G028082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge8 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (-223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-223391326342820636025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH6)) = q11EdgeS003G028082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E2AtanDown ^ 2) 5 0 q11EdgeS003G028082E2AtanH6 q11EdgeS003G028082E2AtanH5 q11EdgeS003G028082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b5e16518c63f605 : q11EdgeS003G028082E2AtanH4 = N3.frac (829125979047972171886271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanH4_exact : hsum (-q11EdgeS003G028082E2AtanDown ^ 2) 4 2 = q11EdgeS003G028082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge8 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (-223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E2AtanH4 = N3.frac (829125979047972171886271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b5e16518c63f605
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-223391326342820636025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-223391326342820636025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH5) = N3.frac (-223391326342820636025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-223391326342820636025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829125979047972171886271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH5)) = N3.frac (829125979047972171886271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829125979047972171886271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829125979047972171886271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH5)) = q11EdgeS003G028082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E2AtanDown ^ 2) 4 1 q11EdgeS003G028082E2AtanH5 q11EdgeS003G028082E2AtanH4 q11EdgeS003G028082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e26518a2da60b121 : q11EdgeS003G028082E2AtanH3 = N3.frac (62654838827378488820342809932792754185585452631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanH3_exact : hsum (-q11EdgeS003G028082E2AtanDown ^ 2) 3 3 = q11EdgeS003G028082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge8 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (-223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E2AtanH3 = N3.frac (62654838827378488820342809932792754185585452631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e26518a2da60b121
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E2AtanH4 = N3.frac (829125979047972171886271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b5e16518c63f605
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-223391326342820636025 : Int) * (829125979047972171886271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-20579950240535135174538960426433116465056975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH4) = N3.frac (-20579950240535135174538960426433116465056975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-20579950240535135174538960426433116465056975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62654838827378488820342809932792754185585452631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH4)) = N3.frac (62654838827378488820342809932792754185585452631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62654838827378488820342809932792754185585452631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62654838827378488820342809932792754185585452631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH4)) = q11EdgeS003G028082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E2AtanDown ^ 2) 3 2 q11EdgeS003G028082E2AtanH4 q11EdgeS003G028082E2AtanH3 q11EdgeS003G028082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_528c4a4d0a9a814c : q11EdgeS003G028082E2AtanH2 = N3.frac (33144671556192369539938271013176955898418933509350169474399913178875237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanH2_exact : hsum (-q11EdgeS003G028082E2AtanDown ^ 2) 2 4 = q11EdgeS003G028082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge8 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (-223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E2AtanH2 = N3.frac (33144671556192369539938271013176955898418933509350169474399913178875237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_528c4a4d0a9a814c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E2AtanH3 = N3.frac (62654838827378488820342809932792754185585452631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e26518a2da60b121
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-223391326342820636025 : Int) * (62654838827378488820342809932792754185585452631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-13996547547443737418298314806245818300405683843963164463946929631775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH3) = N3.frac (-13996547547443737418298314806245818300405683843963164463946929631775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-13996547547443737418298314806245818300405683843963164463946929631775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33144671556192369539938271013176955898418933509350169474399913178875237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH3)) = N3.frac (33144671556192369539938271013176955898418933509350169474399913178875237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33144671556192369539938271013176955898418933509350169474399913178875237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33144671556192369539938271013176955898418933509350169474399913178875237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH3)) = q11EdgeS003G028082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E2AtanDown ^ 2) 2 3 q11EdgeS003G028082E2AtanH3 q11EdgeS003G028082E2AtanH2 q11EdgeS003G028082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_be5409e7a9f17624 : q11EdgeS003G028082E2AtanH1 = N3.frac (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanH1_exact : hsum (-q11EdgeS003G028082E2AtanDown ^ 2) 1 5 = q11EdgeS003G028082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge8 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (-223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E2AtanH1 = N3.frac (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_be5409e7a9f17624
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E2AtanH2 = N3.frac (33144671556192369539938271013176955898418933509350169474399913178875237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_528c4a4d0a9a814c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-223391326342820636025 : Int) * (33144671556192369539938271013176955898418933509350169474399913178875237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-1480846428026994865268482994542887671753494407425784366957706008593826514636210068492522585 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH2) = N3.frac (-1480846428026994865268482994542887671753494407425784366957706008593826514636210068492522585) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-1480846428026994865268482994542887671753494407425784366957706008593826514636210068492522585 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH2)) = N3.frac (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH2)) = q11EdgeS003G028082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E2AtanDown ^ 2) 1 4 q11EdgeS003G028082E2AtanH2 q11EdgeS003G028082E2AtanH1 q11EdgeS003G028082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b4e65875e0cb1a5a : q11EdgeS003G028082E2AtanH0 = N3.frac (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanH0_exact : hsum (-q11EdgeS003G028082E2AtanDown ^ 2) 0 6 = q11EdgeS003G028082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge8 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (-223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082E2AtanH0 = N3.frac (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b4e65875e0cb1a5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082E2AtanH1 = N3.frac (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_be5409e7a9f17624
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-223391326342820636025 : Int) * (2505185783560005873686919639136725231400148577774156107682851915578816281764522191812467999477 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-186545591641549365457179563137426715717350551050082366046102150842088503126128545305517558937703887869221502452975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH1) = N3.frac (-186545591641549365457179563137426715717350551050082366046102150842088503126128545305517558937703887869221502452975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-186545591641549365457179563137426715717350551050082366046102150842088503126128545305517558937703887869221502452975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH1)) = N3.frac (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082E2AtanDown ^ 2)) * q11EdgeS003G028082E2AtanH1)) = q11EdgeS003G028082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082E2AtanDown ^ 2) 0 5 q11EdgeS003G028082E2AtanH1 q11EdgeS003G028082E2AtanH0 q11EdgeS003G028082E2AtanH1_exact hBridge33
theorem q11EdgeS003G028082E2AtanP0_exact : (q11EdgeS003G028082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c7e82aa625ef851 : q11EdgeS003G028082E2AtanP1 = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanP1_exact : (q11EdgeS003G028082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G028082E2AtanP1 = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7c7e82aa625ef851
  have hBridge2 : q11EdgeS003G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge10 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (223391326342820636025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E2AtanP0 * (q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223391326342820636025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (223391326342820636025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E2AtanP0 * (q11EdgeS003G028082E2AtanDown ^ 2)) = q11EdgeS003G028082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2AtanDown ^ 2) 0 q11EdgeS003G028082E2AtanP0 q11EdgeS003G028082E2AtanP1 q11EdgeS003G028082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e47c738d6a1c3f16 : q11EdgeS003G028082E2AtanP2 = N3.frac (49903684685204589041102226784585527800625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanP2_exact : (q11EdgeS003G028082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G028082E2AtanP2 = N3.frac (49903684685204589041102226784585527800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e47c738d6a1c3f16
  have hBridge2 : q11EdgeS003G028082E2AtanP1 = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7c7e82aa625ef851
  have hBridge3 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge10 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223391326342820636025 : Int) * (223391326342820636025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (49903684685204589041102226784585527800625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E2AtanP1 * (q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (49903684685204589041102226784585527800625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49903684685204589041102226784585527800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (49903684685204589041102226784585527800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E2AtanP1 * (q11EdgeS003G028082E2AtanDown ^ 2)) = q11EdgeS003G028082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2AtanDown ^ 2) 1 q11EdgeS003G028082E2AtanP1 q11EdgeS003G028082E2AtanP2 q11EdgeS003G028082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9af8e70ea3aeef3b : q11EdgeS003G028082E2AtanP3 = N3.frac (11148050311221758650949784065280687669126883685370581892515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanP3_exact : (q11EdgeS003G028082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G028082E2AtanP3 = N3.frac (11148050311221758650949784065280687669126883685370581892515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9af8e70ea3aeef3b
  have hBridge2 : q11EdgeS003G028082E2AtanP2 = N3.frac (49903684685204589041102226784585527800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e47c738d6a1c3f16
  have hBridge3 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge10 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49903684685204589041102226784585527800625 : Int) * (223391326342820636025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (11148050311221758650949784065280687669126883685370581892515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E2AtanP2 * (q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (11148050311221758650949784065280687669126883685370581892515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11148050311221758650949784065280687669126883685370581892515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (11148050311221758650949784065280687669126883685370581892515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E2AtanP2 * (q11EdgeS003G028082E2AtanDown ^ 2)) = q11EdgeS003G028082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2AtanDown ^ 2) 2 q11EdgeS003G028082E2AtanP2 q11EdgeS003G028082E2AtanP3 q11EdgeS003G028082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_55e69c147e795a0e : q11EdgeS003G028082E2AtanP4 = N3.frac (2490377745160323043219385917294374324194039275602154111805593816685304749750390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanP4_exact : (q11EdgeS003G028082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G028082E2AtanP4 = N3.frac (2490377745160323043219385917294374324194039275602154111805593816685304749750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_55e69c147e795a0e
  have hBridge2 : q11EdgeS003G028082E2AtanP3 = N3.frac (11148050311221758650949784065280687669126883685370581892515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9af8e70ea3aeef3b
  have hBridge3 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge10 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11148050311221758650949784065280687669126883685370581892515625 : Int) * (223391326342820636025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2490377745160323043219385917294374324194039275602154111805593816685304749750390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E2AtanP3 * (q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (2490377745160323043219385917294374324194039275602154111805593816685304749750390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2490377745160323043219385917294374324194039275602154111805593816685304749750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2490377745160323043219385917294374324194039275602154111805593816685304749750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E2AtanP3 * (q11EdgeS003G028082E2AtanDown ^ 2)) = q11EdgeS003G028082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2AtanDown ^ 2) 3 q11EdgeS003G028082E2AtanP3 q11EdgeS003G028082E2AtanP4 q11EdgeS003G028082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1db6d1995727bf33 : q11EdgeS003G028082E2AtanP5 = N3.frac (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanP5_exact : (q11EdgeS003G028082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G028082E2AtanP5 = N3.frac (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1db6d1995727bf33
  have hBridge2 : q11EdgeS003G028082E2AtanP4 = N3.frac (2490377745160323043219385917294374324194039275602154111805593816685304749750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_55e69c147e795a0e
  have hBridge3 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge10 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2490377745160323043219385917294374324194039275602154111805593816685304749750390625 : Int) * (223391326342820636025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E2AtanP4 * (q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E2AtanP4 * (q11EdgeS003G028082E2AtanDown ^ 2)) = q11EdgeS003G028082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2AtanDown ^ 2) 4 q11EdgeS003G028082E2AtanP4 q11EdgeS003G028082E2AtanP5 q11EdgeS003G028082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b5d14384ff51410 : q11EdgeS003G028082E2AtanP6 = N3.frac (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanP6_exact : (q11EdgeS003G028082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G028082E2AtanP6 = N3.frac (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6b5d14384ff51410
  have hBridge2 : q11EdgeS003G028082E2AtanP5 = N3.frac (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1db6d1995727bf33
  have hBridge3 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14946281355 : Int) * (14946281355 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (223391326342820636025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082E2AtanDown ^ 2) = (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanDown) := pow_two q11EdgeS003G028082E2AtanDown
  have hBridge10 : (q11EdgeS003G028082E2AtanDown ^ 2) = N3.frac (223391326342820636025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (556328787586007529751501240241050056398845768047474745468364594395993786149701362317101124054697265625 : Int) * (223391326342820636025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082E2AtanP5 * (q11EdgeS003G028082E2AtanDown ^ 2)) = N3.frac (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082E2AtanP5 * (q11EdgeS003G028082E2AtanDown ^ 2)) = q11EdgeS003G028082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082E2AtanDown ^ 2) 5 q11EdgeS003G028082E2AtanP5 q11EdgeS003G028082E2AtanP6 q11EdgeS003G028082E2AtanP5_exact hBridge19
def q11EdgeS003G028082E2AtanSeries : QI := ⟨((2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905 : Rat) / (1001 * 2 ^ 494)), ((2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS003G028082E2AtanShifted : QI := ⟨((17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Rat) / (477313995361328125 * 2 ^ 494)), ((17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G028082E2AtanPositive : QI := ⟨((17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Rat) / (477313995361328125 * 2 ^ 494)), ((17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G028082E2AtanValue : QI := ⟨((767263261895 : Rat) / 1099511627776), ((767263261897 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_613307f2c7d15edb : q11EdgeS003G028082E2AtanSeries.lo = N3.frac (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d5e3602e1ddf723 : q11EdgeS003G028082E2AtanSeries.hi = N3.frac (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanSeries_exact : atser q11EdgeS003G028082E2AtanRatio = q11EdgeS003G028082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082E2AtanRatio q11EdgeS003G028082E2AtanDown q11EdgeS003G028082E2AtanUp q11EdgeS003G028082E2AtanH0 q11EdgeS003G028082E2AtanP6 q11EdgeS003G028082E2AtanSeries
    q11EdgeS003G028082E2AtanDown_exact q11EdgeS003G028082E2AtanUp_exact q11EdgeS003G028082E2AtanH0_exact q11EdgeS003G028082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E2AtanDown = N3.frac (14946281355) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G028082E2AtanUp = N3.frac (59785125421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082E2AtanH0 = N3.frac (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b4e65875e0cb1a5a
  have hBridge7 : q11EdgeS003G028082E2AtanP6 = N3.frac (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6b5d14384ff51410
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14946281355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14946281355 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (14946281355 : Int) * (189435609228506881843635700918803714721228894688064879723455059857090447522204197522125638792695952633512675700898577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (2831357914185098342588720302055072330242642451363482652840993917322439920349726545927683635054736227030233652984501958161131835 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanH0) = N3.frac (2831357914185098342588720302055072330242642451363482652840993917322439920349726545927683635054736227030233652984501958161131835) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14946281355 : Int) * (124279025741531549916424538287941497109326045642128241619605372430162957743167962311812109472026893779216712240390869140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1857509285258218053660107884877543619575906272596820340238042780410775654928364193734380028064974456550872232662954325348768310546875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanP6) = N3.frac (1857509285258218053660107884877543619575906272596820340238042780410775654928364193734380028064974456550872232662954325348768310546875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1857509285258218053660107884877543619575906272596820340238042780410775654928364193734380028064974456550872232662954325348768310546875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1857509285258218053660107884877543619575906272596820340238042780410775654928364193734380028064974456550872232662954325348768310546875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanP6) / (13 : Rat)) = N3.frac (1857509285258218053660107884877543619575906272596820340238042780410775654928364193734380028064974456550872232662954325348768310546875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2831357914185098342588720302055072330242642451363482652840993917322439920349726545927683635054736227030233652984501958161131835 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1857509285258218053660107884877543619575906272596820340238042780410775654928364193734380028064974456550872232662954325348768310546875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanH0) - ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanP6) / (13 : Rat))) = N3.frac (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2831357914185098342588720302055072330242642451363482652840993917322439920349726545927683635054736227030233652984501958161131835 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1857509285258218053660107884877543619575906272596820340238042780410775654928364193734380028064974456550872232662954325348768310546875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2781107620710727006999400965938513665899723245847814339940976523012619635765193309666548108159579922894882761992403893308652670292094114351919063438655 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanH0) + ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanP6) / (13 : Rat))) = N3.frac (2781107620710727006999400965938513665899723245847814339940976523012619635765193309666548108159579922894882761992403893308652670292094114351919063438655) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59785125421 : Int) * 274877906944 - (14946281355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G028082E2AtanUp - q11EdgeS003G028082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((2781107620710727006999400965938513665899723245847814339940976523012619635765193309666548108159579922894882761992403893308652670292094114351919063438655 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanH0) + ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G028082E2AtanUp - q11EdgeS003G028082E2AtanDown)) = N3.frac (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082E2AtanSeries.lo = N3.frac (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_613307f2c7d15edb
  have hBridge52 : q11EdgeS003G028082E2AtanSeries.hi = N3.frac (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d5e3602e1ddf723
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanH0) - ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanP6) / (13 : Rat))) = q11EdgeS003G028082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanH0) + ((q11EdgeS003G028082E2AtanDown * q11EdgeS003G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G028082E2AtanUp - q11EdgeS003G028082E2AtanDown)) = q11EdgeS003G028082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_55e50f9d869f09b2 : q11EdgeS003G028082E2AtanShifted.lo = N3.frac (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07847dc5042d5448 : q11EdgeS003G028082E2AtanShifted.hi = N3.frac (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanShifted_exact : atanS q11EdgeS003G028082E2AtanReduced = q11EdgeS003G028082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082E2AtanReduced q11EdgeS003G028082E2AtanRatio q11EdgeS003G028082E2AtanIndex q11EdgeS003G028082E2AtanSeries q11EdgeS003G028082E2AtanShifted
    q11EdgeS003G028082E2AtanIndex_exact q11EdgeS003G028082E2AtanRatio_exact q11EdgeS003G028082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082E2AtanSeries.lo = N3.frac (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_613307f2c7d15edb
  have hBridge9 : q11EdgeS003G028082E2AtanSeries.hi = N3.frac (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d5e3602e1ddf723
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2781107620710726720942971036172933402243108974706096925251410543102287239106605126407097249191494087800358439986337584474328840197128010641599239219905 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G028082E2AtanSeries.lo) = N3.frac (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2781107620757291203032674725774665546328260368336646020072048867226493023885501785020244832719549026367809311056488583492836506715228075070654632760639 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G028082E2AtanSeries.hi) = N3.frac (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082E2AtanShifted.lo = N3.frac (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55e50f9d869f09b2
  have hBridge21 : q11EdgeS003G028082E2AtanShifted.hi = N3.frac (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07847dc5042d5448
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G028082E2AtanSeries.lo) = q11EdgeS003G028082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G028082E2AtanSeries.hi) = q11EdgeS003G028082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3808b004ebcbe415 : q11EdgeS003G028082E2AtanPositive.lo = N3.frac (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1b3d45a90d7258a : q11EdgeS003G028082E2AtanPositive.hi = N3.frac (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082E2AtanPositive_exact : atanP q11EdgeS003G028082E2AtanMagnitude = q11EdgeS003G028082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082E2AtanMagnitude q11EdgeS003G028082E2AtanReduced q11EdgeS003G028082E2AtanShifted q11EdgeS003G028082E2AtanPositive
    q11EdgeS003G028082E2AtanReduced_exact q11EdgeS003G028082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E2AtanMagnitude = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hInt5 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (67856177951902577441 : Int) * 1 ≤ (1 : Int) * 80918746130000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13062568178097422559 rfl
  have hBridge8 : q11EdgeS003G028082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082E2AtanShifted.lo = N3.frac (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55e50f9d869f09b2
  have hBridge10 : q11EdgeS003G028082E2AtanShifted.hi = N3.frac (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07847dc5042d5448
  have hBridge11 : q11EdgeS003G028082E2AtanPositive.lo = N3.frac (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3808b004ebcbe415
  have hBridge12 : q11EdgeS003G028082E2AtanPositive.hi = N3.frac (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1b3d45a90d7258a
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G028082E2AtanShifted.lo = q11EdgeS003G028082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G028082E2AtanShifted.hi = q11EdgeS003G028082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G028082E2AtanValue_exact : atanI q11EdgeS003G028082E2AtanArgument = q11EdgeS003G028082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082E2AtanArgument q11EdgeS003G028082E2AtanMagnitude q11EdgeS003G028082E2AtanPositive q11EdgeS003G028082E2AtanValue
    q11EdgeS003G028082E2AtanMagnitude_exact q11EdgeS003G028082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E2AtanArgument = N3.frac (67856177951902577441) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (67856177951902577441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67856177951902577441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082E2AtanPositive.lo = N3.frac (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3808b004ebcbe415
  have hBridge10 : q11EdgeS003G028082E2AtanPositive.hi = N3.frac (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1b3d45a90d7258a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (767263261895 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11219998452799312173519811267333018398380022684016555129526251902778295784229629740375930741464352400607401749524295325750467660287315636561076379009671898934210985984 rfl
  have hInt13 : (17035959690107939422657889201939109060127633223803099160428951737807102882341935344502259248657348622076460363961640788254926311907612894421920242395405970654801123509 : Int) * 1099511627776 < ((767263261895 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13193050757093720823456585818783852477044561228543102073676999008041994142009318585721150580149362155103432297761079904861590337017118532123271012990328101065789014015 rfl
  have hBridge14 : (rdn q11EdgeS003G028082E2AtanPositive.lo) = N3.frac (767263261895) 1099511627776 := root129_rdn_cert (767263261895 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((767263261897 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11220148455595278666201435932679199433136866543993413977580575024318747219291573275242958099059672481454035337889711338669401316172690909950593412042432064244391346175 rfl
  have hInt17 : (17035959690130143097995156869985277262537771563195042740489327304826373824553996636515082437528468503481061469345483181999607552734235229695989042460397439430419064651 : Int) * 1099511627776 ≤ (767263261897 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13192900754297754330774961153437671442287717368566243225622675886501542706947375050854123222554042074256798709395663891942656681131743258733753979957567935755608653824 rfl
  have hBridge18 : (rup q11EdgeS003G028082E2AtanPositive.hi) = N3.frac (767263261897) 1099511627776 := root129_rup_cert (767263261897 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082E2AtanValue.lo = N3.frac (767263261895) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082E2AtanValue.hi = N3.frac (767263261897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (767263261895 : Int) * 1099511627776 = (767263261895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082E2AtanPositive.lo) = q11EdgeS003G028082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (767263261897 : Int) * 1099511627776 = (767263261897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082E2AtanPositive.hi) = q11EdgeS003G028082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082E2 : EV := ⟨⟨((-151428920137 : Rat) / 549755813888), ((-18928615017 : Rat) / 68719476736)⟩, ⟨((-45997701385 : Rat) / 68719476736), ((-735963222159 : Rat) / 1099511627776)⟩, ⟨((767263261895 : Rat) / 1099511627776), ((767263261897 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082E2AtU_exact : edge q11EdgeS003G028082E2U q11EdgeS003G028082Y = q11EdgeS003G028082E2 := by
  refine q11Edge082_exact q11EdgeS003G028082E2U q11EdgeS003G028082Y q11EdgeS003G028082E2LogArgument q11EdgeS003G028082E2AtanArgument q11EdgeS003G028082E2LogValue q11EdgeS003G028082E2AtanValue q11EdgeS003G028082E2
    q11EdgeS003G028082E2LogArgument_exact q11EdgeS003G028082E2AtanArgument_exact q11EdgeS003G028082E2LogValue_exact q11EdgeS003G028082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082E2U = N3.frac (67856177951902577441) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (67856177951902577441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67856177951902577441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082E2LogValue.lo = N3.frac (-45997701385) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G028082E2LogValue.hi = N3.frac (-735963222159) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-45997701385 : Int) * (68719476736 : Int) = (-45997701385 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.lo) = N3.frac (-45997701385) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-735963222159 : Int) * (1099511627776 : Int) = (-735963222159 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.hi) = N3.frac (-735963222159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082E2AtanValue.lo = N3.frac (767263261895) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082E2AtanValue.hi = N3.frac (767263261897) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-45997701385 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-114717178121 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.lo) - (1 : Rat)) = N3.frac (-114717178121) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (67856177951902577441 : Int) * (-114717178121 : Int) * (14172914985811494141291397120000 : Int) = (-7784269252718680947138193368361 : Int) * 206243057412379045000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7784269252718680947138193368361) (14172914985811494141291397120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (767263261895 : Int) * (354322874645287353532284928 : Int) = (97009345475245637056796875 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.lo) = N3.frac (97009345475245637056796875) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7784269252718680947138193368361 : Int) * 354322874645287353532284928 + (97009345475245637056796875 : Int) * 14172914985811494141291397120000) * (14172914985811494141291397120000 : Int) = (-3903895433708855464866318368361 : Int) * 14172914985811494141291397120000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.lo)) = N3.frac (-3903895433708855464866318368361) (14172914985811494141291397120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-735963222159 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1835474849935 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1835474849935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (45353327954596781252132470784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (67856177951902577441 : Int) * (-1835474849935 : Int) * (45353327954596781252132470784000 : Int) = (-24909661608686207795251838263267 : Int) * 206243057412379045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.hi) - (1 : Rat))) = N3.frac (-24909661608686207795251838263267) (45353327954596781252132470784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (767263261897 : Int) * (354322874645287353532284928 : Int) = (97009345475498508138453125 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.hi) = N3.frac (97009345475498508138453125) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (45353327954596781252132470784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (45353327954596781252132470784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-24909661608686207795251838263267 : Int) * 354322874645287353532284928 + (97009345475498508138453125 : Int) * 45353327954596781252132470784000) * (45353327954596781252132470784000 : Int) = (-12492465387822398753529838263267 : Int) * 45353327954596781252132470784000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.hi)) = N3.frac (-12492465387822398753529838263267) (45353327954596781252132470784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14172914985811494141291397120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-302857840274 : Int) * 14172914985811494141291397120000 ≤ (-3903895433708855464866318368361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5361295875437849626412123684864 rfl
  have hInt80 : (-3903895433708855464866318368361 : Int) * 1099511627776 < ((-302857840274 : Int)+1) * 14172914985811494141291397120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8811619110373644514879273435135 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.lo))) = N3.frac (-302857840274) 1099511627776 := root129_rdn_cert (-302857840274 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (45353327954596781252132470784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-302857840272 : Int)-1) * 45353327954596781252132470784000 < (-12492465387822398753529838263267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22312991091710882706803086327807 rfl
  have hInt84 : (-12492465387822398753529838263267 : Int) * 1099511627776 ≤ (-302857840272 : Int) * 45353327954596781252132470784000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23040336862885898545329384456192 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.hi))) = N3.frac (-302857840272) 1099511627776 := root129_rup_cert (-302857840272 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082E2.g.lo = N3.frac (-151428920137) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-302857840274 : Int) * 549755813888 = (-151428920137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.lo))) = q11EdgeS003G028082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082E2.g.hi = N3.frac (-18928615017) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-302857840272 : Int) * 68719476736 = (-18928615017 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082E2AtanValue.hi))) = q11EdgeS003G028082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082E2.l.lo = N3.frac (-45997701385) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-45997701385 : Int) * 68719476736 = (-45997701385 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.lo) = q11EdgeS003G028082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082E2.l.hi = N3.frac (-735963222159) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-735963222159 : Int) * 1099511627776 = (-735963222159 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082E2LogValue.hi) = q11EdgeS003G028082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082E2.a.lo = N3.frac (767263261895) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (767263261895 : Int) * 1099511627776 = (767263261895 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082E2AtanValue.lo = q11EdgeS003G028082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082E2.a.hi = N3.frac (767263261897) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (767263261897 : Int) * 1099511627776 = (767263261897 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082E2AtanValue.hi = q11EdgeS003G028082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082E2_exact : edge (q11EdgeS003G028082X - 2) q11EdgeS003G028082Y = q11EdgeS003G028082E2 := by
  rw [q11EdgeS003G028082E2U_exact]
  exact q11EdgeS003G028082E2AtU_exact

end Li2Lean.P0.Q11Data
end
