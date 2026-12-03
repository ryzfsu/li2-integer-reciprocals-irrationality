/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G027.Coordinates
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
def q11EdgeS003G027082P05U : Rat := ((93852929445164677 : Rat) / 64313861251302500)
def q11EdgeS003G027082P05LogArgument : Rat := ((9402876727186273861374455648514329 : Rat) / 4136272749051789171057946506250000)
def q11EdgeS003G027082P05AtanArgument : Rat := ((4939627865534983 : Rat) / 1283287375000000)
theorem q11EdgeS003G027082P05U_exact : q11EdgeS003G027082X - pinnedEdge 5 = q11EdgeS003G027082P05U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (28 : Int) * 128627722502605000) * (64313861251302500 : Int) = (93852929445164677 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 5) = N3.frac (93852929445164677) (64313861251302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P05U = N3.frac (93852929445164677) (64313861251302500) := rfl
  have hInt9 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93852929445164677 : Int) * 64313861251302500 = (93852929445164677 : Int) * 64313861251302500 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 5) = q11EdgeS003G027082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P05LogArgument_exact : q11EdgeS003G027082P05U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P05LogArgument := by
  have hBridge1 : q11EdgeS003G027082P05U = N3.frac (93852929445164677) (64313861251302500) := rfl
  have hInt2 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93852929445164677 : Int) * (93852929445164677 : Int) * (4136272749051789171057946506250000 : Int) = (8808372365439058845749455648514329 : Int) * 64313861251302500 * 64313861251302500 := rfl
  have hBridge6 : (q11EdgeS003G027082P05U * q11EdgeS003G027082P05U) = N3.frac (8808372365439058845749455648514329) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05U ^ 2) = (q11EdgeS003G027082P05U * q11EdgeS003G027082P05U) := pow_two q11EdgeS003G027082P05U
  have hBridge8 : (q11EdgeS003G027082P05U ^ 2) = N3.frac (8808372365439058845749455648514329) (4136272749051789171057946506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt10 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9752984050000 : Int) * (9752984050000 : Int) * (661803639848286267369271441 : Int) = (95120697879554402500000000 : Int) * 25725544500521 * 25725544500521 := rfl
  have hBridge14 : (q11EdgeS003G027082Y * q11EdgeS003G027082Y) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G027082Y ^ 2) = (q11EdgeS003G027082Y * q11EdgeS003G027082Y) := pow_two q11EdgeS003G027082Y
  have hBridge16 : (q11EdgeS003G027082Y ^ 2) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := hBridge15.trans hBridge14
  have hInt17 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((8808372365439058845749455648514329 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 4136272749051789171057946506250000) * (4136272749051789171057946506250000 : Int) = (9402876727186273861374455648514329 : Int) * 4136272749051789171057946506250000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P05U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (9402876727186273861374455648514329) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P05LogArgument = N3.frac (9402876727186273861374455648514329) (4136272749051789171057946506250000) := rfl
  have hInt23 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9402876727186273861374455648514329 : Int) * 4136272749051789171057946506250000 = (9402876727186273861374455648514329 : Int) * 4136272749051789171057946506250000 := rfl
  have hBridge26 : ((q11EdgeS003G027082P05U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P05AtanArgument_exact : q11EdgeS003G027082P05U / q11EdgeS003G027082Y = q11EdgeS003G027082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P05U = N3.frac (93852929445164677) (64313861251302500) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1283287375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93852929445164677 : Int) * 25725544500521 * (1283287375000000 : Int) = (4939627865534983 : Int) * 64313861251302500 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P05U / q11EdgeS003G027082Y) = N3.frac (4939627865534983) (1283287375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P05AtanArgument = N3.frac (4939627865534983) (1283287375000000) := rfl
  have hInt10 : (1283287375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1283287375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939627865534983 : Int) * 1283287375000000 = (4939627865534983 : Int) * 1283287375000000 := rfl
  have hBridge13 : (q11EdgeS003G027082P05U / q11EdgeS003G027082Y) = q11EdgeS003G027082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P05LogK : Int := 1
def q11EdgeS003G027082P05LogDown : Rat := ((624872495319 : Rat) / 549755813888)
def q11EdgeS003G027082P05LogUp : Rat := ((1249744990639 : Rat) / 1099511627776)
def q11EdgeS003G027082P05LogY : Rat := ((75116681431 : Rat) / 1174628309207)
theorem q11EdgeS003G027082P05LogK_exact : logRed q11EdgeS003G027082P05LogArgument = q11EdgeS003G027082P05LogK := by
  have hBridge1 : q11EdgeS003G027082P05LogArgument = N3.frac (9402876727186273861374455648514329) (4136272749051789171057946506250000) := rfl
  have hInt2 : (4136272749051789171057946506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-312005251966111004861827304360231 : Int) * 9402876727186273861374455648514329 + (709273082425373181882056935481357 : Int) * 4136272749051789171057946506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P05LogArgument.num = (9402876727186273861374455648514329 : Int) ∧ q11EdgeS003G027082P05LogArgument.den = (4136272749051789171057946506250000 : Nat) := N3.canonical hInt2 (-312005251966111004861827304360231) (709273082425373181882056935481357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 112 ≤ 9402876727186273861374455648514329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9402876727186273861374455648514329 : Nat) < 2 ^ (112 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9402876727186273861374455648514329 = 112 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 111 ≤ 4136272749051789171057946506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4136272749051789171057946506250000 : Nat) < 2 ^ (111 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4136272749051789171057946506250000 = 111 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8272545498103578342115893012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9402876727186273861374455648514329 : Int) * 1 * (8272545498103578342115893012500000 : Int) = (9402876727186273861374455648514329 : Int) * 4136272749051789171057946506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P05LogArgument / pow2z (1 : Int)) = N3.frac (9402876727186273861374455648514329) (8272545498103578342115893012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8272545498103578342115893012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8272545498103578342115893012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9402876727186273861374455648514329 : Int) * 3 ≤ (4 : Int) * 8272545498103578342115893012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4881551810855491784340205104457013 rfl
  have hBridge42 : (q11EdgeS003G027082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8272545498103578342115893012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8272545498103578342115893012499999 rfl
  have hInt45 : (2 : Int) * 8272545498103578342115893012500000 ≤ (9402876727186273861374455648514329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11663539185351664899891580920542987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (112 : Int) - 111 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9402876727186273861374455648514329 : Int) - (Nat.log2 4136272749051789171057946506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G027082P05LogDown_exact : rdn (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK) = q11EdgeS003G027082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogArgument = N3.frac (9402876727186273861374455648514329) (4136272749051789171057946506250000) := rfl
  have hInt10 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8272545498103578342115893012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9402876727186273861374455648514329 : Int) * 1 * (8272545498103578342115893012500000 : Int) = (9402876727186273861374455648514329 : Int) * 4136272749051789171057946506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK) = N3.frac (9402876727186273861374455648514329) (8272545498103578342115893012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8272545498103578342115893012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1249744990638 : Int) * 8272545498103578342115893012500000 ≤ (9402876727186273861374455648514329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5761883762022428746085477875402304 rfl
  have hInt18 : (9402876727186273861374455648514329 : Int) * 1099511627776 < ((1249744990638 : Int)+1) * 8272545498103578342115893012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2510661736081149596030415137097695 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK)) = N3.frac (1249744990638) 1099511627776 := root129_rdn_cert (1249744990638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P05LogDown = N3.frac (624872495319) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1249744990638 : Int) * 549755813888 = (624872495319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK)) = q11EdgeS003G027082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P05LogUp_exact : rup (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK) = q11EdgeS003G027082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogArgument = N3.frac (9402876727186273861374455648514329) (4136272749051789171057946506250000) := rfl
  have hInt10 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8272545498103578342115893012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9402876727186273861374455648514329 : Int) * 1 * (8272545498103578342115893012500000 : Int) = (9402876727186273861374455648514329 : Int) * 4136272749051789171057946506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK) = N3.frac (9402876727186273861374455648514329) (8272545498103578342115893012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8272545498103578342115893012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1249744990639 : Int)-1) * 8272545498103578342115893012500000 < (9402876727186273861374455648514329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5761883762022428746085477875402303 rfl
  have hInt18 : (9402876727186273861374455648514329 : Int) * 1099511627776 ≤ (1249744990639 : Int) * 8272545498103578342115893012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2510661736081149596030415137097696 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK)) = N3.frac (1249744990639) 1099511627776 := root129_rup_cert (1249744990639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P05LogUp = N3.frac (1249744990639) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1249744990639 : Int) * 1099511627776 = (1249744990639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P05LogArgument / pow2z q11EdgeS003G027082P05LogK)) = q11EdgeS003G027082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P05LogY_exact : logCoordinate q11EdgeS003G027082P05LogDown = q11EdgeS003G027082P05LogY := by
  have hBridge1 : q11EdgeS003G027082P05LogDown = N3.frac (624872495319) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((624872495319 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (75116681431 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P05LogDown - (1 : Rat)) = N3.frac (75116681431) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((624872495319 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1174628309207 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P05LogDown + (1 : Rat)) = N3.frac (1174628309207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75116681431 : Int) * 549755813888 * (1174628309207 : Int) = (75116681431 : Int) * 549755813888 * (1174628309207 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P05LogDown - (1 : Rat)) / (q11EdgeS003G027082P05LogDown + (1 : Rat))) = N3.frac (75116681431) (1174628309207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P05LogDown = ((q11EdgeS003G027082P05LogDown - (1 : Rat)) / (q11EdgeS003G027082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P05LogDown = N3.frac (75116681431) (1174628309207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt23 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75116681431 : Int) * 1174628309207 = (75116681431 : Int) * 1174628309207 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P05LogDown = q11EdgeS003G027082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P05LogH0 : Rat := ((1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492 : Rat) / 1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435)
def q11EdgeS003G027082P05LogH1 : Rat := ((381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937 : Rat) / 1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315)
def q11EdgeS003G027082P05LogH2 : Rat := ((165964089340729489601623844014537479869337634862358395372946252784426567712 : Rat) / 827395841973047236835331297058292245819682790556136130639610816615010175435)
def q11EdgeS003G027082P05LogH3 : Rat := ((17188111147514487280372257002952705002115750712525 : Rat) / 119934023359005080710870274503776145876250508242463)
def q11EdgeS003G027082P05LogH4 : Rat := ((1384368268650755333866108 : Rat) / 12417764983114460408719641)
def q11EdgeS003G027082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P05LogP1 : Rat := ((5642515829206340207761 : Rat) / 1379751664790495600968849)
def q11EdgeS003G027082P05LogP2 : Rat := ((31837984882844113017943758579076852644633121 : Rat) / 1903714656492144138267782134980573744067468384801)
def q11EdgeS003G027082P05LogP3 : Rat := ((179646333671480074658630250338893969121062841062451889488761852081 : Rat) / 2626653466581102339159781895423149986729151716051225811554320052746064049)
def q11EdgeS003G027082P05LogP4 : Rat := ((1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641 : Rat) / 3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601)
def q11EdgeS003G027082P05LogP5 : Rat := ((5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801 : Rat) / 5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249)
def q11EdgeS003G027082P05LogP6 : Rat := ((32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561 : Rat) / 6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401)
theorem q11EdgeS003G027082P05LogH6_exact : hsum (q11EdgeS003G027082P05LogY ^ 2) 6 0 = q11EdgeS003G027082P05LogH6 := by
  have hBridge1 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt2 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge6 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge8 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P05LogH5_exact : hsum (q11EdgeS003G027082P05LogY ^ 2) 5 1 = q11EdgeS003G027082P05LogH5 := by
  have hBridge1 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt2 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge6 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge8 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5642515829206340207761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1379751664790495600968849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH6)) = q11EdgeS003G027082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 5 0 q11EdgeS003G027082P05LogH6 q11EdgeS003G027082P05LogH5 q11EdgeS003G027082P05LogH6_exact hBridge32
theorem q11EdgeS003G027082P05LogH4_exact : hsum (q11EdgeS003G027082P05LogY ^ 2) 4 2 = q11EdgeS003G027082P05LogH4 := by
  have hBridge1 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt2 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge6 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge8 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogH4 = N3.frac (1384368268650755333866108) (12417764983114460408719641) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5642515829206340207761 : Int) * (1 : Int) * (1379751664790495600968849 : Int) = (512955984473303655251 : Int) * 1379751664790495600968849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH5) = N3.frac (512955984473303655251) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12417764983114460408719641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1379751664790495600968849 + (512955984473303655251 : Int) * 9) * (12417764983114460408719641 : Int) = (1384368268650755333866108 : Int) * 9 * 1379751664790495600968849 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH5)) = N3.frac (1384368268650755333866108) (12417764983114460408719641) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12417764983114460408719641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12417764983114460408719641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1384368268650755333866108 : Int) * 12417764983114460408719641 = (1384368268650755333866108 : Int) * 12417764983114460408719641 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH5)) = q11EdgeS003G027082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 4 1 q11EdgeS003G027082P05LogH5 q11EdgeS003G027082P05LogH4 q11EdgeS003G027082P05LogH5_exact hBridge32
theorem q11EdgeS003G027082P05LogH3_exact : hsum (q11EdgeS003G027082P05LogY ^ 2) 3 3 = q11EdgeS003G027082P05LogH3 := by
  have hBridge1 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt2 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge6 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge8 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogH3 = N3.frac (17188111147514487280372257002952705002115750712525) (119934023359005080710870274503776145876250508242463) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P05LogH4 = N3.frac (1384368268650755333866108) (12417764983114460408719641) := rfl
  have hInt19 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12417764983114460408719641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17133431908429297244410039214825163696607215463209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5642515829206340207761 : Int) * (1384368268650755333866108 : Int) * (17133431908429297244410039214825163696607215463209 : Int) = (7811319869312862280316826875363043644076464188 : Int) * 1379751664790495600968849 * 12417764983114460408719641 := rfl
  have hBridge23 : ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH4) = N3.frac (7811319869312862280316826875363043644076464188) (17133431908429297244410039214825163696607215463209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17133431908429297244410039214825163696607215463209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119934023359005080710870274503776145876250508242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17133431908429297244410039214825163696607215463209 + (7811319869312862280316826875363043644076464188 : Int) * 7) * (119934023359005080710870274503776145876250508242463 : Int) = (17188111147514487280372257002952705002115750712525 : Int) * 7 * 17133431908429297244410039214825163696607215463209 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH4)) = N3.frac (17188111147514487280372257002952705002115750712525) (119934023359005080710870274503776145876250508242463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119934023359005080710870274503776145876250508242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119934023359005080710870274503776145876250508242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17188111147514487280372257002952705002115750712525 : Int) * 119934023359005080710870274503776145876250508242463 = (17188111147514487280372257002952705002115750712525 : Int) * 119934023359005080710870274503776145876250508242463 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH4)) = q11EdgeS003G027082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 3 2 q11EdgeS003G027082P05LogH4 q11EdgeS003G027082P05LogH3 q11EdgeS003G027082P05LogH4_exact hBridge32
theorem q11EdgeS003G027082P05LogH2_exact : hsum (q11EdgeS003G027082P05LogY ^ 2) 2 4 = q11EdgeS003G027082P05LogH2 := by
  have hBridge1 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt2 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge6 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge8 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogH2 = N3.frac (165964089340729489601623844014537479869337634862358395372946252784426567712) (827395841973047236835331297058292245819682790556136130639610816615010175435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P05LogH3 = N3.frac (17188111147514487280372257002952705002115750712525) (119934023359005080710870274503776145876250508242463) := rfl
  have hInt19 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119934023359005080710870274503776145876250508242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165479168394609447367066259411658449163936558111227226127922163323002035087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5642515829206340207761 : Int) * (17188111147514487280372257002952705002115750712525 : Int) * (165479168394609447367066259411658449163936558111227226127922163323002035087 : Int) = (96984189224008446911516920575806141080215350226233849004817892284906525 : Int) * 1379751664790495600968849 * 119934023359005080710870274503776145876250508242463 := rfl
  have hBridge23 : ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH3) = N3.frac (96984189224008446911516920575806141080215350226233849004817892284906525) (165479168394609447367066259411658449163936558111227226127922163323002035087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165479168394609447367066259411658449163936558111227226127922163323002035087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (827395841973047236835331297058292245819682790556136130639610816615010175435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165479168394609447367066259411658449163936558111227226127922163323002035087 + (96984189224008446911516920575806141080215350226233849004817892284906525 : Int) * 5) * (827395841973047236835331297058292245819682790556136130639610816615010175435 : Int) = (165964089340729489601623844014537479869337634862358395372946252784426567712 : Int) * 5 * 165479168394609447367066259411658449163936558111227226127922163323002035087 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH3)) = N3.frac (165964089340729489601623844014537479869337634862358395372946252784426567712) (827395841973047236835331297058292245819682790556136130639610816615010175435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (827395841973047236835331297058292245819682790556136130639610816615010175435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (827395841973047236835331297058292245819682790556136130639610816615010175435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165964089340729489601623844014537479869337634862358395372946252784426567712 : Int) * 827395841973047236835331297058292245819682790556136130639610816615010175435 = (165964089340729489601623844014537479869337634862358395372946252784426567712 : Int) * 827395841973047236835331297058292245819682790556136130639610816615010175435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH3)) = q11EdgeS003G027082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 2 3 q11EdgeS003G027082P05LogH3 q11EdgeS003G027082P05LogH2 q11EdgeS003G027082P05LogH3_exact hBridge32
theorem q11EdgeS003G027082P05LogH1_exact : hsum (q11EdgeS003G027082P05LogY ^ 2) 1 5 = q11EdgeS003G027082P05LogH1 := by
  have hBridge1 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt2 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge6 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge8 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogH1 = N3.frac (381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937) (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P05LogH2 = N3.frac (165964089340729489601623844014537479869337634862358395372946252784426567712) (827395841973047236835331297058292245819682790556136130639610816615010175435) := rfl
  have hInt19 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (827395841973047236835331297058292245819682790556136130639610816615010175435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5642515829206340207761 : Int) * (165964089340729489601623844014537479869337634862358395372946252784426567712 : Int) * (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) = (936455001184881384159684732359553189373437576356839964873844977642058543881325315974942214412832 : Int) * 1379751664790495600968849 * 827395841973047236835331297058292245819682790556136130639610816615010175435 := rfl
  have hBridge23 : ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH2) = N3.frac (936455001184881384159684732359553189373437576356839964873844977642058543881325315974942214412832) (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 + (936455001184881384159684732359553189373437576356839964873844977642058543881325315974942214412832 : Int) * 3) * (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) = (381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937 : Int) * 3 * 1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH2)) = N3.frac (381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937) (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937 : Int) * 1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 = (381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937 : Int) * 1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH2)) = q11EdgeS003G027082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 1 4 q11EdgeS003G027082P05LogH2 q11EdgeS003G027082P05LogH1 q11EdgeS003G027082P05LogH2_exact hBridge32
theorem q11EdgeS003G027082P05LogH0_exact : hsum (q11EdgeS003G027082P05LogY ^ 2) 0 6 = q11EdgeS003G027082P05LogH0 := by
  have hBridge1 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt2 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge6 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge8 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P05LogH0 = N3.frac (1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492) (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P05LogH1 = N3.frac (381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937) (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315) := rfl
  have hInt19 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5642515829206340207761 : Int) * (381470051802200128555413432904922615987890514203089951651882319896348260948548629163718802034420937 : Int) * (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) = (2152450805662076812143220605808280229278612665052453321867377389632407544732943358781868940057191021166676218613908292057 : Int) * 1379751664790495600968849 * 1141600790403045741513761244517689188395551229880199335061025424756118607214001911543231579460024315 := rfl
  have hBridge23 : ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH1) = N3.frac (2152450805662076812143220605808280229278612665052453321867377389632407544732943358781868940057191021166676218613908292057) (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 + (2152450805662076812143220605808280229278612665052453321867377389632407544732943358781868940057191021166676218613908292057 : Int) * 1) * (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) = (1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492 : Int) * 1 * 1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH1)) = N3.frac (1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492) (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492 : Int) * 1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 = (1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492 : Int) * 1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P05LogY ^ 2) * q11EdgeS003G027082P05LogH1)) = q11EdgeS003G027082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 0 5 q11EdgeS003G027082P05LogH1 q11EdgeS003G027082P05LogH0 q11EdgeS003G027082P05LogH1_exact hBridge32
theorem q11EdgeS003G027082P05LogP0_exact : (q11EdgeS003G027082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P05LogP0 := by
  have hBridge1 : q11EdgeS003G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P05LogP1_exact : (q11EdgeS003G027082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P05LogP1 := by
  have hBridge1 : q11EdgeS003G027082P05LogP1 = N3.frac (5642515829206340207761) (1379751664790495600968849) := rfl
  have hBridge2 : q11EdgeS003G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt4 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge8 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge10 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5642515829206340207761 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1 * 1379751664790495600968849 := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogP0 * (q11EdgeS003G027082P05LogY ^ 2)) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5642515829206340207761 : Int) * 1379751664790495600968849 = (5642515829206340207761 : Int) * 1379751664790495600968849 := rfl
  have hBridge19 : (q11EdgeS003G027082P05LogP0 * (q11EdgeS003G027082P05LogY ^ 2)) = q11EdgeS003G027082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 0 q11EdgeS003G027082P05LogP0 q11EdgeS003G027082P05LogP1 q11EdgeS003G027082P05LogP0_exact hBridge19
theorem q11EdgeS003G027082P05LogP2_exact : (q11EdgeS003G027082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P05LogP2 := by
  have hBridge1 : q11EdgeS003G027082P05LogP2 = N3.frac (31837984882844113017943758579076852644633121) (1903714656492144138267782134980573744067468384801) := rfl
  have hBridge2 : q11EdgeS003G027082P05LogP1 = N3.frac (5642515829206340207761) (1379751664790495600968849) := rfl
  have hBridge3 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt4 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge8 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge10 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge9.trans hBridge8
  have hInt11 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1903714656492144138267782134980573744067468384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5642515829206340207761 : Int) * (5642515829206340207761 : Int) * (1903714656492144138267782134980573744067468384801 : Int) = (31837984882844113017943758579076852644633121 : Int) * 1379751664790495600968849 * 1379751664790495600968849 := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogP1 * (q11EdgeS003G027082P05LogY ^ 2)) = N3.frac (31837984882844113017943758579076852644633121) (1903714656492144138267782134980573744067468384801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1903714656492144138267782134980573744067468384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1903714656492144138267782134980573744067468384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31837984882844113017943758579076852644633121 : Int) * 1903714656492144138267782134980573744067468384801 = (31837984882844113017943758579076852644633121 : Int) * 1903714656492144138267782134980573744067468384801 := rfl
  have hBridge19 : (q11EdgeS003G027082P05LogP1 * (q11EdgeS003G027082P05LogY ^ 2)) = q11EdgeS003G027082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 1 q11EdgeS003G027082P05LogP1 q11EdgeS003G027082P05LogP2 q11EdgeS003G027082P05LogP1_exact hBridge19
theorem q11EdgeS003G027082P05LogP3_exact : (q11EdgeS003G027082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P05LogP3 := by
  have hBridge1 : q11EdgeS003G027082P05LogP3 = N3.frac (179646333671480074658630250338893969121062841062451889488761852081) (2626653466581102339159781895423149986729151716051225811554320052746064049) := rfl
  have hBridge2 : q11EdgeS003G027082P05LogP2 = N3.frac (31837984882844113017943758579076852644633121) (1903714656492144138267782134980573744067468384801) := rfl
  have hBridge3 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt4 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge8 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge10 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge9.trans hBridge8
  have hInt11 : (1903714656492144138267782134980573744067468384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2626653466581102339159781895423149986729151716051225811554320052746064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31837984882844113017943758579076852644633121 : Int) * (5642515829206340207761 : Int) * (2626653466581102339159781895423149986729151716051225811554320052746064049 : Int) = (179646333671480074658630250338893969121062841062451889488761852081 : Int) * 1903714656492144138267782134980573744067468384801 * 1379751664790495600968849 := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogP2 * (q11EdgeS003G027082P05LogY ^ 2)) = N3.frac (179646333671480074658630250338893969121062841062451889488761852081) (2626653466581102339159781895423149986729151716051225811554320052746064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2626653466581102339159781895423149986729151716051225811554320052746064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2626653466581102339159781895423149986729151716051225811554320052746064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179646333671480074658630250338893969121062841062451889488761852081 : Int) * 2626653466581102339159781895423149986729151716051225811554320052746064049 = (179646333671480074658630250338893969121062841062451889488761852081 : Int) * 2626653466581102339159781895423149986729151716051225811554320052746064049 := rfl
  have hBridge19 : (q11EdgeS003G027082P05LogP2 * (q11EdgeS003G027082P05LogY ^ 2)) = q11EdgeS003G027082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 2 q11EdgeS003G027082P05LogP2 q11EdgeS003G027082P05LogP3 q11EdgeS003G027082P05LogP2_exact hBridge19
theorem q11EdgeS003G027082P05LogP4_exact : (q11EdgeS003G027082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P05LogP4 := by
  have hBridge1 : q11EdgeS003G027082P05LogP4 = N3.frac (1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641) (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601) := rfl
  have hBridge2 : q11EdgeS003G027082P05LogP3 = N3.frac (179646333671480074658630250338893969121062841062451889488761852081) (2626653466581102339159781895423149986729151716051225811554320052746064049) := rfl
  have hBridge3 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt4 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge8 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge10 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge9.trans hBridge8
  have hInt11 : (2626653466581102339159781895423149986729151716051225811554320052746064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179646333671480074658630250338893969121062841062451889488761852081 : Int) * (5642515829206340207761 : Int) * (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 : Int) = (1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641 : Int) * 2626653466581102339159781895423149986729151716051225811554320052746064049 * 1379751664790495600968849 := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogP3 * (q11EdgeS003G027082P05LogY ^ 2)) = N3.frac (1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641) (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641 : Int) * 3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 = (1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641 : Int) * 3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 := rfl
  have hBridge19 : (q11EdgeS003G027082P05LogP3 * (q11EdgeS003G027082P05LogY ^ 2)) = q11EdgeS003G027082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 3 q11EdgeS003G027082P05LogP3 q11EdgeS003G027082P05LogP4 q11EdgeS003G027082P05LogP3_exact hBridge19
theorem q11EdgeS003G027082P05LogP5_exact : (q11EdgeS003G027082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P05LogP5 := by
  have hBridge1 : q11EdgeS003G027082P05LogP5 = N3.frac (5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801) (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249) := rfl
  have hBridge2 : q11EdgeS003G027082P05LogP4 = N3.frac (1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641) (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601) := rfl
  have hBridge3 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt4 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge8 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge10 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge9.trans hBridge8
  have hInt11 : (3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1013657281400210268932698087520875392124841120245985989177260712831577222782044690200641 : Int) * (5642515829206340207761 : Int) * (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 : Int) = (5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801 : Int) * 3624129493343002354011940458786314883795400729778410587495318808749582880044450512835655807809601 * 1379751664790495600968849 := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogP4 * (q11EdgeS003G027082P05LogY ^ 2)) = N3.frac (5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801) (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801 : Int) * 5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 = (5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801 : Int) * 5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 := rfl
  have hBridge19 : (q11EdgeS003G027082P05LogP4 * (q11EdgeS003G027082P05LogY ^ 2)) = q11EdgeS003G027082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 4 q11EdgeS003G027082P05LogP4 q11EdgeS003G027082P05LogP5 q11EdgeS003G027082P05LogP4_exact hBridge19
theorem q11EdgeS003G027082P05LogP6_exact : (q11EdgeS003G027082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P05LogP6 := by
  have hBridge1 : q11EdgeS003G027082P05LogP6 = N3.frac (32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561) (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401) := rfl
  have hBridge2 : q11EdgeS003G027082P05LogP5 = N3.frac (5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801) (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249) := rfl
  have hBridge3 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hInt4 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge8 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge10 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge9.trans hBridge8
  have hInt11 : (5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5719577255690951980423665722395225375106342754933700377645588991445128963526077184192680512242776144715374801 : Int) * (5642515829206340207761 : Int) * (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 : Int) = (32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561 : Int) * 5000398701856342842532998811011297149159348549868014325348796464636282596245281890099340017919076449024311521996124119249 * 1379751664790495600968849 := rfl
  have hBridge15 : (q11EdgeS003G027082P05LogP5 * (q11EdgeS003G027082P05LogY ^ 2)) = N3.frac (32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561) (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561 : Int) * 6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 = (32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561 : Int) * 6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 := rfl
  have hBridge19 : (q11EdgeS003G027082P05LogP5 * (q11EdgeS003G027082P05LogY ^ 2)) = q11EdgeS003G027082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05LogY ^ 2) 5 q11EdgeS003G027082P05LogP5 q11EdgeS003G027082P05LogP6 q11EdgeS003G027082P05LogP5_exact hBridge19
def q11EdgeS003G027082P05LogPositive : QI := ⟨((902941595483 : Rat) / 1099511627776), ((902941595485 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P05LogPositive_exact : logPos q11EdgeS003G027082P05LogArgument q11EdgeS003G027082P05LogK = q11EdgeS003G027082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P05LogArgument q11EdgeS003G027082P05LogK q11EdgeS003G027082P05LogDown q11EdgeS003G027082P05LogUp q11EdgeS003G027082P05LogY q11EdgeS003G027082P05LogH0 q11EdgeS003G027082P05LogP6 q11EdgeS003G027082P05LogPositive
    q11EdgeS003G027082P05LogDown_exact q11EdgeS003G027082P05LogUp_exact q11EdgeS003G027082P05LogY_exact q11EdgeS003G027082P05LogH0_exact q11EdgeS003G027082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P05LogDown = N3.frac (624872495319) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082P05LogUp = N3.frac (1249744990639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P05LogY = N3.frac (75116681431) (1174628309207) := rfl
  have hBridge7 : q11EdgeS003G027082P05LogH0 = N3.frac (1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492) (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435) := rfl
  have hBridge8 : q11EdgeS003G027082P05LogP6 = N3.frac (32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561) (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (624872495319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624872495318 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1174628309207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174628309206 rfl
  have hInt15 : (0 : Int) * 1174628309207 ≤ (75116681431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75116681431 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G027082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75116681431 : Int) * (1577278041890410072210037846074366882214473405873476965806738263750061425361996738740073974584566272463824805647393005855492 : Int) * (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 : Int) = (118479892200793406408155119004021631026321298646419533532821238071311419495598892877999073062242855257972275397610710136504510185769052 : Int) * 1174628309207 * 1575125591084747995397894625468558601985194793208424512484870886360429017817263795381292105644509081442658129428779097563435 := rfl
  have hBridge21 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0) = N3.frac (118479892200793406408155119004021631026321298646419533532821238071311419495598892877999073062242855257972275397610710136504510185769052) (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (118479892200793406408155119004021631026321298646419533532821238071311419495598892877999073062242855257972275397610710136504510185769052 : Int) * (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 : Int) = (236959784401586812816310238008043262052642597292839067065642476142622838991197785755998146124485710515944550795221420273009020371538104 : Int) * 1 * 1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) = N3.frac (236959784401586812816310238008043262052642597292839067065642476142622838991197785755998146124485710515944550795221420273009020371538104) (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8104122999942663330637525933251508292536207300818163229305366182049216983513645521558382455418594820560380602617155817053153796884025476075735473943144710007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75116681431 : Int) * (32272805201604755640863793216068272563020246507466734147930410479961200754162256528048357733597332249411767348082210067649324030561 : Int) * (8104122999942663330637525933251508292536207300818163229305366182049216983513645521558382455418594820560380602617155817053153796884025476075735473943144710007 : Int) = (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791 : Int) * 1174628309207 * 6899308433502522102847177215411503085905982674588872704978770890595495948634060938668499126998492508894311564966746704812336707430632661210274401 := rfl
  have hBridge31 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) = N3.frac (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791) (8104122999942663330637525933251508292536207300818163229305366182049216983513645521558382455418594820560380602617155817053153796884025476075735473943144710007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1174628309207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (75116681431 : Int) * (75116681431 : Int) * (1379751664790495600968849 : Int) = (5642515829206340207761 : Int) * 1174628309207 * 1174628309207 := rfl
  have hBridge36 : (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) = N3.frac (5642515829206340207761) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G027082P05LogY ^ 2) = (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogY) := pow_two q11EdgeS003G027082P05LogY
  have hBridge38 : (q11EdgeS003G027082P05LogY ^ 2) = N3.frac (5642515829206340207761) (1379751664790495600968849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1379751664790495600968849 - (5642515829206340207761 : Int) * 1) * (1379751664790495600968849 : Int) = (1374109148961289260761088 : Int) * 1 * 1379751664790495600968849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2)) = N3.frac (1374109148961289260761088) (1379751664790495600968849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8104122999942663330637525933251508292536207300818163229305366182049216983513645521558382455418594820560380602617155817053153796884025476075735473943144710007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379751664790495600968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8070981063262373090229661207163829324663641152154534000676137694774521718268619800401240425269822654548886021825793069209289755372488510545133453388529270784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1374109148961289260761088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791 : Int) * 1379751664790495600968849 * (8070981063262373090229661207163829324663641152154534000676137694774521718268619800401240425269822654548886021825793069209289755372488510545133453388529270784 : Int) = (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791 : Int) * 8104122999942663330637525933251508292536207300818163229305366182049216983513645521558382455418594820560380602617155817053153796884025476075735473943144710007 * (1374109148961289260761088 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))) = N3.frac (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791) (8070981063262373090229661207163829324663641152154534000676137694774521718268619800401240425269822654548886021825793069209289755372488510545133453388529270784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8070981063262373090229661207163829324663641152154534000676137694774521718268619800401240425269822654548886021825793069209289755372488510545133453388529270784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791 : Int) * (4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 : Int) = (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791 : Int) * 1 * 8070981063262373090229661207163829324663641152154534000676137694774521718268619800401240425269822654548886021825793069209289755372488510545133453388529270784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2)))) = N3.frac (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791) (4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G027082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G027082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G027082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1249744990639 : Int) * 549755813888 - (624872495319 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G027082P05LogUp - q11EdgeS003G027082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1249744990638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (624872495319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1249744990638 : Int) = (1 : Int) * 1099511627776 * (624872495319 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G027082P05LogUp - q11EdgeS003G027082P05LogDown) / q11EdgeS003G027082P05LogDown) = N3.frac (1) (1249744990638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((236959784401586812816310238008043262052642597292839067065642476142622838991197785755998146124485710515944550795221420273009020371538104 : Int) * 4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 - (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791 : Int) * 1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045) * (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) = (54268101280352252320361095925512229947293122326799503160664842719415646054273647587528297103442272079943086192373511921869066880043807248967294647010458073137 : Int) * 1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 * 4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) = N3.frac (54268101280352252320361095925512229947293122326799503160664842719415646054273647587528297103442272079943086192373511921869066880043807248967294647010458073137) (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G027082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54268101280352252320361095925512229947293122326799503160664842719415646054273647587528297103442272079943086192373511921869066880043807248967294647010458073137 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160) * (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 : Int) = (33185285007370565975157656224020758187797636418156997048606372359765317718219381164127240186932460248550441053107892998832459324395529073059284771251304269408955319910496097 : Int) * 423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) + ((q11EdgeS003G027082P05LogK : Rat) * L2.lo)) = N3.frac (33185285007370565975157656224020758187797636418156997048606372359765317718219381164127240186932460248550441053107892998832459324395529073059284771251304269408955319910496097) (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((236959784401586812816310238008043262052642597292839067065642476142622838991197785755998146124485710515944550795221420273009020371538104 : Int) * 4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 + (2424226027213664159449365800673659380462869728104469031820057871980309326290643170901508604037355972210526365028579062450035232226143545212791 : Int) * 1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045) * (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) = (54268101280352761407826810794985714314111263795269400363307744657912328266426763452486818138508161396749934037127676132405722881646921756366062137154952759247 : Int) * 1850187109844554010879911581121685510789265033592951691848397151413250175189832249663822761932186523338546178894660160097240947477046045 * 4035490531631186545114830603581914662331820576077267000338068847387260859134309900200620212634911327274443010912896534604644877686244255272566726694264635392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) = N3.frac (54268101280352761407826810794985714314111263795269400363307744657912328266426763452486818138508161396749934037127676132405722881646921756366062137154952759247) (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1249744990638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54268101280352761407826810794985714314111263795269400363307744657912328266426763452486818138508161396749934037127676132405722881646921756366062137154952759247 : Int) * 1249744990638 + (1 : Int) * 423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160) * (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) = (54268101280691811781299370544124267846880940179919510164573155597329788983454580825649766409613536362375070458994811986252691663157397449133890040043961583567 : Int) * 423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 * 1249744990638 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) + ((q11EdgeS003G027082P05LogUp - q11EdgeS003G027082P05LogDown) / q11EdgeS003G027082P05LogDown)) = N3.frac (54268101280691811781299370544124267846880940179919510164573155597329788983454580825649766409613536362375070458994811986252691663157397449133890040043961583567) (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G027082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54268101280691811781299370544124267846880940179919510164573155597329788983454580825649766409613536362375070458994811986252691663157397449133890040043961583567 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160) * (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 : Int) = (33185285007402948888877024312212106500826436912016870633683005244592193019982575292840574432269027824191410271261652550238121984923659064237805270022071400950552639160879263 : Int) * 423726505821274587237057213376101039544841160488113035035497228975662390209102539521065122326665689363816516145854136133487712157055646803619506302897786716160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) + ((q11EdgeS003G027082P05LogUp - q11EdgeS003G027082P05LogDown) / q11EdgeS003G027082P05LogDown)) + ((q11EdgeS003G027082P05LogK : Rat) * L2.hi)) = N3.frac (33185285007402948888877024312212106500826436912016870633683005244592193019982575292840574432269027824191410271261652550238121984923659064237805270022071400950552639160879263) (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (902941595483 : Int) * 40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 ≤ (33185285007370565975157656224020758187797636418156997048606372359765317718219381164127240186932460248550441053107892998832459324395529073059284771251304269408955319910496097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33261832603346276844810582205930459083909430130701570550311691631763227658977264033298812744876578335879369176065414740790006057923989774255268124965977226444386240164790272 rfl
  have hInt114 : (33185285007370565975157656224020758187797636418156997048606372359765317718219381164127240186932460248550441053107892998832459324395529073059284771251304269408955319910496097 : Int) * 1099511627776 < ((902941595483 : Int)+1) * 40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7147875974885018477326984682506911172976209106522344076334085972879868331118116704107452735800615245112043572829671178922796081077441386063059426198438773555613759835209727 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) + ((q11EdgeS003G027082P05LogK : Rat) * L2.lo))) = N3.frac (902941595483) 1099511627776 := root129_rdn_cert (902941595483 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((902941595485 : Int)-1) * 40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 < (33185285007402948888877024312212106500826436912016870633683005244592193019982575292840574432269027824191410271261652550238121984923659064237805270022071400950552639160879263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28457514200827150628051522735981108599646089670671100820834309020540911015566079862266499333823456361438170247318029602304314356942152824766516459341541970551121200533209087 rfl
  have hInt118 : (33185285007402948888877024312212106500826436912016870633683005244592193019982575292840574432269027824191410271261652550238121984923659064237805270022071400950552639160879263 : Int) * 1099511627776 ≤ (902941595485 : Int) * 40409708578231295322137566888437370256885639237223914626645777604643095990095380737406265480677193580991412748895085919712802139001431160318327551164416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11952194377404144694086044152456261657239549566552813805811468584102184974529300875139766146853737219553242501577056317408487782059278335551811091822874029448878799466790912 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) + ((q11EdgeS003G027082P05LogUp - q11EdgeS003G027082P05LogDown) / q11EdgeS003G027082P05LogDown)) + ((q11EdgeS003G027082P05LogK : Rat) * L2.hi))) = N3.frac (902941595485) 1099511627776 := root129_rup_cert (902941595485 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G027082P05LogPositive.lo = N3.frac (902941595483) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G027082P05LogPositive.hi = N3.frac (902941595485) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (902941595483 : Int) * 1099511627776 = (902941595483 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) + ((q11EdgeS003G027082P05LogK : Rat) * L2.lo))) = q11EdgeS003G027082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (902941595485 : Int) * 1099511627776 = (902941595485 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082P05LogY * q11EdgeS003G027082P05LogP6) / ((1 : Rat) - (q11EdgeS003G027082P05LogY ^ 2))))) + ((q11EdgeS003G027082P05LogUp - q11EdgeS003G027082P05LogDown) / q11EdgeS003G027082P05LogDown)) + ((q11EdgeS003G027082P05LogK : Rat) * L2.hi))) = q11EdgeS003G027082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G027082P05LogValue : QI := ⟨((902941595483 : Rat) / 1099511627776), ((902941595485 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P05LogValue_exact : logI q11EdgeS003G027082P05LogArgument = q11EdgeS003G027082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P05LogArgument q11EdgeS003G027082P05LogK q11EdgeS003G027082P05LogPositive q11EdgeS003G027082P05LogValue q11EdgeS003G027082P05LogK_exact q11EdgeS003G027082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P05LogArgument = N3.frac (9402876727186273861374455648514329) (4136272749051789171057946506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4136272749051789171057946506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4136272749051789171057946506249999 rfl
  have hInt7 : (0 : Int) * 4136272749051789171057946506250000 < (9402876727186273861374455648514329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9402876727186273861374455648514328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P05LogPositive.lo = N3.frac (902941595483) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082P05LogPositive.hi = N3.frac (902941595485) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082P05LogValue.lo = N3.frac (902941595483) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082P05LogValue.hi = N3.frac (902941595485) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (902941595483 : Int) * 1099511627776 = (902941595483 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082P05LogPositive.lo = q11EdgeS003G027082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (902941595485 : Int) * 1099511627776 = (902941595485 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082P05LogPositive.hi = q11EdgeS003G027082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P05AtanMagnitude : Rat := ((4939627865534983 : Rat) / 1283287375000000)
def q11EdgeS003G027082P05AtanReduced : Rat := ((1283287375000000 : Rat) / 4939627865534983)
def q11EdgeS003G027082P05AtanRatio : Rat := ((193521634465017 : Rat) / 21041798837139932)
def q11EdgeS003G027082P05AtanDown : Rat := ((10112219443 : Rat) / 1099511627776)
def q11EdgeS003G027082P05AtanUp : Rat := ((2528054861 : Rat) / 274877906944)
def q11EdgeS003G027082P05AtanIndex : Nat := 1
theorem q11EdgeS003G027082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P05AtanArgument = q11EdgeS003G027082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P05AtanArgument = N3.frac (4939627865534983) (1283287375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1283287375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283287374999999 rfl
  have hInt5 : (0 : Int) * 1283287375000000 ≤ (4939627865534983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4939627865534983 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P05AtanMagnitude = N3.frac (4939627865534983) (1283287375000000) := rfl
  have hInt8 : (1283287375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1283287375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4939627865534983 : Int) * 1283287375000000 = (4939627865534983 : Int) * 1283287375000000 := rfl
  have hBridge11 : q11EdgeS003G027082P05AtanArgument = q11EdgeS003G027082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P05AtanMagnitude = q11EdgeS003G027082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P05AtanMagnitude = N3.frac (4939627865534983) (1283287375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1283287375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283287374999999 rfl
  have hInt5 : (1 : Int) * 1283287375000000 < (4939627865534983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3656340490534982 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1283287375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1283287375000000 * (4939627865534983 : Int) = (1283287375000000 : Int) * 1 * (4939627865534983 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P05AtanMagnitude) = N3.frac (1283287375000000) (4939627865534983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P05AtanReduced = N3.frac (1283287375000000) (4939627865534983) := rfl
  have hInt14 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1283287375000000 : Int) * 4939627865534983 = (1283287375000000 : Int) * 4939627865534983 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P05AtanMagnitude) = q11EdgeS003G027082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P05AtanIndex_exact : atIdx q11EdgeS003G027082P05AtanReduced = q11EdgeS003G027082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P05AtanReduced = N3.frac (1283287375000000) (4939627865534983) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4939627865534983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4939627865534982 rfl
  have hInt12 : (1 : Int) * 4939627865534983 ≤ (1283287375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5326671134465017 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4939627865534983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4939627865534982 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1283287375000000 : Int) * 8 < (3 : Int) * 4939627865534983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4552584596604948 rfl
  have hBridge25 : q11EdgeS003G027082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P05AtanIndex]
theorem q11EdgeS003G027082P05AtanRatio_exact : (q11EdgeS003G027082P05AtanReduced - (q11EdgeS003G027082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P05AtanReduced * ((q11EdgeS003G027082P05AtanIndex : Rat) / 4)) = q11EdgeS003G027082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P05AtanReduced = N3.frac (1283287375000000) (4939627865534983) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19758511462139932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1283287375000000 : Int) * 4 - (1 : Int) * 4939627865534983) * (19758511462139932 : Int) = (193521634465017 : Int) * 4939627865534983 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P05AtanReduced - ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (193521634465017) (19758511462139932) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1283287375000000 : Int) * (1 : Int) * (4939627865534983 : Int) = (320821843750000 : Int) * 4939627865534983 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P05AtanReduced * ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (320821843750000) (4939627865534983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4939627865534983 + (320821843750000 : Int) * 1) * (4939627865534983 : Int) = (5260449709284983 : Int) * 1 * 4939627865534983 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P05AtanReduced * ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5260449709284983) (4939627865534983) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19758511462139932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4939627865534983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21041798837139932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5260449709284983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (193521634465017 : Int) * 4939627865534983 * (21041798837139932 : Int) = (193521634465017 : Int) * 19758511462139932 * (5260449709284983 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P05AtanReduced - ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P05AtanReduced * ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (193521634465017) (21041798837139932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P05AtanRatio = N3.frac (193521634465017) (21041798837139932) := rfl
  have hInt35 : (21041798837139932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21041798837139932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (193521634465017 : Int) * 21041798837139932 = (193521634465017 : Int) * 21041798837139932 := rfl
  have hBridge38 : ((q11EdgeS003G027082P05AtanReduced - ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P05AtanReduced * ((q11EdgeS003G027082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P05AtanDown_exact : rdn q11EdgeS003G027082P05AtanRatio = q11EdgeS003G027082P05AtanDown := by
  have hBridge1 : q11EdgeS003G027082P05AtanRatio = N3.frac (193521634465017) (21041798837139932) := rfl
  have hInt2 : 0 < (21041798837139932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10112219443 : Int) * 21041798837139932 ≤ (193521634465017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3881693715414316 rfl
  have hInt4 : (193521634465017 : Int) * 1099511627776 < ((10112219443 : Int)+1) * 21041798837139932 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17160105121725615 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P05AtanRatio) = N3.frac (10112219443) 1099511627776 := root129_rdn_cert (10112219443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10112219443 : Int) * 1099511627776 = (10112219443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P05AtanRatio) = q11EdgeS003G027082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P05AtanUp_exact : rup q11EdgeS003G027082P05AtanRatio = q11EdgeS003G027082P05AtanUp := by
  have hBridge1 : q11EdgeS003G027082P05AtanRatio = N3.frac (193521634465017) (21041798837139932) := rfl
  have hInt2 : 0 < (21041798837139932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10112219444 : Int)-1) * 21041798837139932 < (193521634465017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3881693715414315 rfl
  have hInt4 : (193521634465017 : Int) * 1099511627776 ≤ (10112219444 : Int) * 21041798837139932 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17160105121725616 rfl
  have hBridge5 : (rup q11EdgeS003G027082P05AtanRatio) = N3.frac (10112219444) 1099511627776 := root129_rup_cert (10112219444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P05AtanUp = N3.frac (2528054861) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10112219444 : Int) * 274877906944 = (2528054861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P05AtanRatio) = q11EdgeS003G027082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P05AtanH0 : Rat := ((8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G027082P05AtanH1 : Rat := ((2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G027082P05AtanH2 : Rat := ((1224351043628291682561891198605130558360076263546012716292653014374021397213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G027082P05AtanH3 : Rat := ((144679143929367655876200646586621277845913337208239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G027082P05AtanH4 : Rat := ((13297263702922350436695695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G027082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P05AtanP1 : Rat := ((102256982063387230249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G027082P05AtanP2 : Rat := ((10456490380711897729221637994639740602001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G027082P05AtanP3 : Rat := ((1069249149306437636641496640324304274342641286326671257128249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G027082P05AtanP4 : Rat := ((109338191081920447914806603534456802952175144916855135195282976089836601885204001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G027082P05AtanP5 : Rat := ((11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G027082P05AtanP6 : Rat := ((1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G027082P05AtanH6_exact : hsum (-q11EdgeS003G027082P05AtanDown ^ 2) 6 0 = q11EdgeS003G027082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge8 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (-102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P05AtanH5_exact : hsum (-q11EdgeS003G027082P05AtanDown ^ 2) 5 1 = q11EdgeS003G027082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge8 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (-102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-102256982063387230249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH6)) = q11EdgeS003G027082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P05AtanDown ^ 2) 5 0 q11EdgeS003G027082P05AtanH6 q11EdgeS003G027082P05AtanH5 q11EdgeS003G027082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e64bf930e56f411 : q11EdgeS003G027082P05AtanH4 = N3.frac (13297263702922350436695695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanH4_exact : hsum (-q11EdgeS003G027082P05AtanDown ^ 2) 4 2 = q11EdgeS003G027082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge8 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (-102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P05AtanH4 = N3.frac (13297263702922350436695695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e64bf930e56f411
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102256982063387230249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-102256982063387230249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH5) = N3.frac (-102256982063387230249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-102256982063387230249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297263702922350436695695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH5)) = N3.frac (13297263702922350436695695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297263702922350436695695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297263702922350436695695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH5)) = q11EdgeS003G027082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P05AtanDown ^ 2) 4 1 q11EdgeS003G027082P05AtanH5 q11EdgeS003G027082P05AtanH4 q11EdgeS003G027082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_76059ecc98874a25 : q11EdgeS003G027082P05AtanH3 = N3.frac (144679143929367655876200646586621277845913337208239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanH3_exact : hsum (-q11EdgeS003G027082P05AtanDown ^ 2) 3 3 = q11EdgeS003G027082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge8 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (-102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P05AtanH3 = N3.frac (144679143929367655876200646586621277845913337208239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76059ecc98874a25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P05AtanH4 = N3.frac (13297263702922350436695695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e64bf930e56f411
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102256982063387230249 : Int) * (13297263702922350436695695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1359738055961860852021693184391585717712078055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH4) = N3.frac (-1359738055961860852021693184391585717712078055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1359738055961860852021693184391585717712078055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144679143929367655876200646586621277845913337208239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH4)) = N3.frac (144679143929367655876200646586621277845913337208239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144679143929367655876200646586621277845913337208239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144679143929367655876200646586621277845913337208239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH4)) = q11EdgeS003G027082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P05AtanDown ^ 2) 3 2 q11EdgeS003G027082P05AtanH4 q11EdgeS003G027082P05AtanH3 q11EdgeS003G027082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fa7bd5894d121189 : q11EdgeS003G027082P05AtanH2 = N3.frac (1224351043628291682561891198605130558360076263546012716292653014374021397213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanH2_exact : hsum (-q11EdgeS003G027082P05AtanDown ^ 2) 2 4 = q11EdgeS003G027082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge8 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (-102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P05AtanH2 = N3.frac (1224351043628291682561891198605130558360076263546012716292653014374021397213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa7bd5894d121189
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P05AtanH3 = N3.frac (144679143929367655876200646586621277845913337208239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76059ecc98874a25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-102256982063387230249 : Int) * (144679143929367655876200646586621277845913337208239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-14794452625731567866793881942394621674015397758244337124016624352821511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH3) = N3.frac (-14794452625731567866793881942394621674015397758244337124016624352821511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-14794452625731567866793881942394621674015397758244337124016624352821511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224351043628291682561891198605130558360076263546012716292653014374021397213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH3)) = N3.frac (1224351043628291682561891198605130558360076263546012716292653014374021397213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224351043628291682561891198605130558360076263546012716292653014374021397213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224351043628291682561891198605130558360076263546012716292653014374021397213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH3)) = q11EdgeS003G027082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P05AtanDown ^ 2) 2 3 q11EdgeS003G027082P05AtanH3 q11EdgeS003G027082P05AtanH2 q11EdgeS003G027082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a5b91288d94b40e : q11EdgeS003G027082P05AtanH1 = N3.frac (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanH1_exact : hsum (-q11EdgeS003G027082P05AtanDown ^ 2) 1 5 = q11EdgeS003G027082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge8 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (-102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P05AtanH1 = N3.frac (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5b91288d94b40e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P05AtanH2 = N3.frac (1224351043628291682561891198605130558360076263546012716292653014374021397213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa7bd5894d121189
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102256982063387230249 : Int) * (1224351043628291682561891198605130558360076263546012716292653014374021397213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-125198442707587658782550991434805476212746266335527964468299639276614357571614592075193117896037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH2) = N3.frac (-125198442707587658782550991434805476212746266335527964468299639276614357571614592075193117896037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-125198442707587658782550991434805476212746266335527964468299639276614357571614592075193117896037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH2)) = N3.frac (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH2)) = q11EdgeS003G027082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P05AtanDown ^ 2) 1 4 q11EdgeS003G027082P05AtanH2 q11EdgeS003G027082P05AtanH1 q11EdgeS003G027082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a88c5de2329a7d0 : q11EdgeS003G027082P05AtanH0 = N3.frac (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanH0_exact : hsum (-q11EdgeS003G027082P05AtanDown ^ 2) 0 6 = q11EdgeS003G027082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge8 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (-102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P05AtanH0 = N3.frac (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a88c5de2329a7d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P05AtanH1 = N3.frac (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5b91288d94b40e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102256982063387230249 : Int) * (2466939828045943557507467519634397886889910977055598421324364757395387168919068220684446017293849243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-252261821747949628423833763051023287504494169919146586386329756365382893005870550506074657821452554823380883857535351507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH1) = N3.frac (-252261821747949628423833763051023287504494169919146586386329756365382893005870550506074657821452554823380883857535351507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-252261821747949628423833763051023287504494169919146586386329756365382893005870550506074657821452554823380883857535351507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH1)) = N3.frac (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P05AtanDown ^ 2)) * q11EdgeS003G027082P05AtanH1)) = q11EdgeS003G027082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P05AtanDown ^ 2) 0 5 q11EdgeS003G027082P05AtanH1 q11EdgeS003G027082P05AtanH0 q11EdgeS003G027082P05AtanH1_exact hBridge33
theorem q11EdgeS003G027082P05AtanP0_exact : (q11EdgeS003G027082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51884b7002ea47e9 : q11EdgeS003G027082P05AtanP1 = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanP1_exact : (q11EdgeS003G027082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P05AtanP1 = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51884b7002ea47e9
  have hBridge2 : q11EdgeS003G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge10 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (102256982063387230249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05AtanP0 * (q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102256982063387230249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (102256982063387230249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P05AtanP0 * (q11EdgeS003G027082P05AtanDown ^ 2)) = q11EdgeS003G027082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05AtanDown ^ 2) 0 q11EdgeS003G027082P05AtanP0 q11EdgeS003G027082P05AtanP1 q11EdgeS003G027082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_acf95e70ea3563dc : q11EdgeS003G027082P05AtanP2 = N3.frac (10456490380711897729221637994639740602001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanP2_exact : (q11EdgeS003G027082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P05AtanP2 = N3.frac (10456490380711897729221637994639740602001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf95e70ea3563dc
  have hBridge2 : q11EdgeS003G027082P05AtanP1 = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51884b7002ea47e9
  have hBridge3 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge10 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102256982063387230249 : Int) * (102256982063387230249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10456490380711897729221637994639740602001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05AtanP1 * (q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (10456490380711897729221637994639740602001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10456490380711897729221637994639740602001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10456490380711897729221637994639740602001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P05AtanP1 * (q11EdgeS003G027082P05AtanDown ^ 2)) = q11EdgeS003G027082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05AtanDown ^ 2) 1 q11EdgeS003G027082P05AtanP1 q11EdgeS003G027082P05AtanP2 q11EdgeS003G027082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6cb8055b8b0c6d54 : q11EdgeS003G027082P05AtanP3 = N3.frac (1069249149306437636641496640324304274342641286326671257128249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanP3_exact : (q11EdgeS003G027082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P05AtanP3 = N3.frac (1069249149306437636641496640324304274342641286326671257128249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cb8055b8b0c6d54
  have hBridge2 : q11EdgeS003G027082P05AtanP2 = N3.frac (10456490380711897729221637994639740602001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf95e70ea3563dc
  have hBridge3 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge10 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10456490380711897729221637994639740602001 : Int) * (102256982063387230249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1069249149306437636641496640324304274342641286326671257128249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05AtanP2 * (q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (1069249149306437636641496640324304274342641286326671257128249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1069249149306437636641496640324304274342641286326671257128249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1069249149306437636641496640324304274342641286326671257128249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P05AtanP2 * (q11EdgeS003G027082P05AtanDown ^ 2)) = q11EdgeS003G027082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05AtanDown ^ 2) 2 q11EdgeS003G027082P05AtanP2 q11EdgeS003G027082P05AtanP3 q11EdgeS003G027082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92dc77580a1b2d58 : q11EdgeS003G027082P05AtanP4 = N3.frac (109338191081920447914806603534456802952175144916855135195282976089836601885204001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanP4_exact : (q11EdgeS003G027082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P05AtanP4 = N3.frac (109338191081920447914806603534456802952175144916855135195282976089836601885204001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92dc77580a1b2d58
  have hBridge2 : q11EdgeS003G027082P05AtanP3 = N3.frac (1069249149306437636641496640324304274342641286326671257128249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cb8055b8b0c6d54
  have hBridge3 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge10 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1069249149306437636641496640324304274342641286326671257128249 : Int) * (102256982063387230249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (109338191081920447914806603534456802952175144916855135195282976089836601885204001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05AtanP3 * (q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (109338191081920447914806603534456802952175144916855135195282976089836601885204001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109338191081920447914806603534456802952175144916855135195282976089836601885204001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (109338191081920447914806603534456802952175144916855135195282976089836601885204001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P05AtanP3 * (q11EdgeS003G027082P05AtanDown ^ 2)) = q11EdgeS003G027082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05AtanDown ^ 2) 3 q11EdgeS003G027082P05AtanP3 q11EdgeS003G027082P05AtanP4 q11EdgeS003G027082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc4ff29f64f1fe4d : q11EdgeS003G027082P05AtanP5 = N3.frac (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanP5_exact : (q11EdgeS003G027082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P05AtanP5 = N3.frac (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc4ff29f64f1fe4d
  have hBridge2 : q11EdgeS003G027082P05AtanP4 = N3.frac (109338191081920447914806603534456802952175144916855135195282976089836601885204001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92dc77580a1b2d58
  have hBridge3 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge10 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109338191081920447914806603534456802952175144916855135195282976089836601885204001 : Int) * (102256982063387230249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05AtanP4 * (q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P05AtanP4 * (q11EdgeS003G027082P05AtanDown ^ 2)) = q11EdgeS003G027082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05AtanDown ^ 2) 4 q11EdgeS003G027082P05AtanP4 q11EdgeS003G027082P05AtanP5 q11EdgeS003G027082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd28a5e55e2f2e87 : q11EdgeS003G027082P05AtanP6 = N3.frac (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanP6_exact : (q11EdgeS003G027082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P05AtanP6 = N3.frac (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd28a5e55e2f2e87
  have hBridge2 : q11EdgeS003G027082P05AtanP5 = N3.frac (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc4ff29f64f1fe4d
  have hBridge3 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10112219443 : Int) * (10112219443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102256982063387230249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P05AtanDown ^ 2) = (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanDown) := pow_two q11EdgeS003G027082P05AtanDown
  have hBridge10 : (q11EdgeS003G027082P05AtanDown ^ 2) = N3.frac (102256982063387230249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11180593444307144860975166244181143793802391228484195902491256186526277366032905989070155477723026249 : Int) * (102256982063387230249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P05AtanP5 * (q11EdgeS003G027082P05AtanDown ^ 2)) = N3.frac (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P05AtanP5 * (q11EdgeS003G027082P05AtanDown ^ 2)) = q11EdgeS003G027082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P05AtanDown ^ 2) 5 q11EdgeS003G027082P05AtanP5 q11EdgeS003G027082P05AtanP6 q11EdgeS003G027082P05AtanP5_exact hBridge19
def q11EdgeS003G027082P05AtanSeries : QI := ⟨((1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477 : Rat) / (45045 * 2 ^ 520)), ((1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G027082P05AtanShifted : QI := ⟨((3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P05AtanPositive : QI := ⟨((19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082P05AtanValue : QI := ⟨((1447640003169 : Rat) / 1099511627776), ((1447640003171 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1f539ce72a8d927f : q11EdgeS003G027082P05AtanSeries.lo = N3.frac (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd70919604676e01 : q11EdgeS003G027082P05AtanSeries.hi = N3.frac (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanSeries_exact : atser q11EdgeS003G027082P05AtanRatio = q11EdgeS003G027082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P05AtanRatio q11EdgeS003G027082P05AtanDown q11EdgeS003G027082P05AtanUp q11EdgeS003G027082P05AtanH0 q11EdgeS003G027082P05AtanP6 q11EdgeS003G027082P05AtanSeries
    q11EdgeS003G027082P05AtanDown_exact q11EdgeS003G027082P05AtanUp_exact q11EdgeS003G027082P05AtanH0_exact q11EdgeS003G027082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P05AtanDown = N3.frac (10112219443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082P05AtanUp = N3.frac (2528054861) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G027082P05AtanH0 = N3.frac (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a88c5de2329a7d0
  have hBridge7 : q11EdgeS003G027082P05AtanP6 = N3.frac (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd28a5e55e2f2e87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10112219443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10112219443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10112219443 : Int) * (8947243565749390313529336097227385121264926077983340325371848340656978627395348868841215074457856133370581110001712529196333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (90476490346827633593867218433264502215304098239740868268311150995238786669582699279264191955677425475966791424767839201035863726902519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanH0) = N3.frac (90476490346827633593867218433264502215304098239740868268311150995238786669582699279264191955677425475966791424767839201035863726902519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10112219443 : Int) * (1143293743292540565494887026656668783053225549529995859692227831951841795750021114021604149062485918810178573094433806001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11561237219983079543263611508046025353601976305821583644089246278249151246643398276869785398199140330106007193147530208119802277443 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanP6) = N3.frac (11561237219983079543263611508046025353601976305821583644089246278249151246643398276869785398199140330106007193147530208119802277443) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11561237219983079543263611508046025353601976305821583644089246278249151246643398276869785398199140330106007193147530208119802277443 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11561237219983079543263611508046025353601976305821583644089246278249151246643398276869785398199140330106007193147530208119802277443 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanP6) / (13 : Rat)) = N3.frac (11561237219983079543263611508046025353601976305821583644089246278249151246643398276869785398199140330106007193147530208119802277443) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((90476490346827633593867218433264502215304098239740868268311150995238786669582699279264191955677425475966791424767839201035863726902519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11561237219983079543263611508046025353601976305821583644089246278249151246643398276869785398199140330106007193147530208119802277443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanH0) - ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanP6) / (13 : Rat))) = N3.frac (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((90476490346827633593867218433264502215304098239740868268311150995238786669582699279264191955677425475966791424767839201035863726902519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11561237219983079543263611508046025353601976305821583644089246278249151246643398276869785398199140330106007193147530208119802277443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1421931748229117860624237549584957316494070549827124088418904879072068024766642692989756023211875244817333763613694021553436523138715690026440630286194341685467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanH0) + ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanP6) / (13 : Rat))) = N3.frac (1421931748229117860624237549584957316494070549827124088418904879072068024766642692989756023211875244817333763613694021553436523138715690026440630286194341685467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2528054861 : Int) * 1099511627776 - (10112219443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G027082P05AtanUp - q11EdgeS003G027082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1421931748229117860624237549584957316494070549827124088418904879072068024766642692989756023211875244817333763613694021553436523138715690026440630286194341685467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanH0) + ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P05AtanUp - q11EdgeS003G027082P05AtanDown)) = N3.frac (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082P05AtanSeries.lo = N3.frac (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f539ce72a8d927f
  have hBridge52 : q11EdgeS003G027082P05AtanSeries.hi = N3.frac (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd70919604676e01
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanH0) - ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanP6) / (13 : Rat))) = q11EdgeS003G027082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanH0) + ((q11EdgeS003G027082P05AtanDown * q11EdgeS003G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P05AtanUp - q11EdgeS003G027082P05AtanDown)) = q11EdgeS003G027082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00f1fa4055d1ff4e : q11EdgeS003G027082P05AtanShifted.lo = N3.frac (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_449e08cf2ef796a8 : q11EdgeS003G027082P05AtanShifted.hi = N3.frac (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanShifted_exact : atanS q11EdgeS003G027082P05AtanReduced = q11EdgeS003G027082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P05AtanReduced q11EdgeS003G027082P05AtanRatio q11EdgeS003G027082P05AtanIndex q11EdgeS003G027082P05AtanSeries q11EdgeS003G027082P05AtanShifted
    q11EdgeS003G027082P05AtanIndex_exact q11EdgeS003G027082P05AtanRatio_exact q11EdgeS003G027082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P05AtanSeries.lo = N3.frac (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f539ce72a8d927f
  have hBridge9 : q11EdgeS003G027082P05AtanSeries.hi = N3.frac (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd70919604676e01
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1421931748229117860624237469465583382011329315010296337659949178610372225423068039451279314945257105578583704906081212033394035504085841514056288015964559005477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P05AtanSeries.lo) = N3.frac (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1421931748369737024073221419647541363710103726069569691755248504562518750012967562964892365570194433229828759454588425665800284467041144090914171097816182663387 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P05AtanSeries.hi) = N3.frac (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P05AtanShifted.lo = N3.frac (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00f1fa4055d1ff4e
  have hBridge21 : q11EdgeS003G027082P05AtanShifted.hi = N3.frac (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_449e08cf2ef796a8
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P05AtanSeries.lo) = q11EdgeS003G027082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P05AtanSeries.hi) = q11EdgeS003G027082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bee30b48693a3c5f : q11EdgeS003G027082P05AtanPositive.lo = N3.frac (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_479162846cddf106 : q11EdgeS003G027082P05AtanPositive.hi = N3.frac (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P05AtanPositive_exact : atanP q11EdgeS003G027082P05AtanMagnitude = q11EdgeS003G027082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P05AtanMagnitude q11EdgeS003G027082P05AtanReduced q11EdgeS003G027082P05AtanShifted q11EdgeS003G027082P05AtanPositive
    q11EdgeS003G027082P05AtanReduced_exact q11EdgeS003G027082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P05AtanMagnitude = N3.frac (4939627865534983) (1283287375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1283287375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283287374999999 rfl
  have hInt7 : (1 : Int) * 1283287375000000 < (4939627865534983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3656340490534982 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P05AtanShifted.lo = N3.frac (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00f1fa4055d1ff4e
  have hBridge24 : q11EdgeS003G027082P05AtanShifted.hi = N3.frac (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_449e08cf2ef796a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3747813425222785259638026389231074865894274463635414133469624097854238556847665069389547990564942011621038210624357458403970339460010943573124658979679241785393155938006754283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P05AtanShifted.hi) = N3.frac (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3747813425209374771150953562770947865437451674199656047115635351302047612485399184033348168776050720525389850032268526932969805277502040276926763640543226858630823297895472149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P05AtanShifted.lo) = N3.frac (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P05AtanPositive.lo = N3.frac (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee30b48693a3c5f
  have hBridge46 : q11EdgeS003G027082P05AtanPositive.hi = N3.frac (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_479162846cddf106
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P05AtanShifted.hi) = q11EdgeS003G027082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P05AtanShifted.lo) = q11EdgeS003G027082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P05AtanValue_exact : atanI q11EdgeS003G027082P05AtanArgument = q11EdgeS003G027082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P05AtanArgument q11EdgeS003G027082P05AtanMagnitude q11EdgeS003G027082P05AtanPositive q11EdgeS003G027082P05AtanValue
    q11EdgeS003G027082P05AtanMagnitude_exact q11EdgeS003G027082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P05AtanArgument = N3.frac (4939627865534983) (1283287375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1283287375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283287374999999 rfl
  have hInt7 : (0 : Int) * 1283287375000000 ≤ (4939627865534983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4939627865534983 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P05AtanPositive.lo = N3.frac (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee30b48693a3c5f
  have hBridge10 : q11EdgeS003G027082P05AtanPositive.hi = N3.frac (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_479162846cddf106
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1447640003169 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5109595200790943554352662939931330170905442815616981882531320630127322207439847961873412379430279291563516235996893045849641629963740104779069792442572406472957197164899991552 rfl
  have hInt13 : (19413559553237711670334942238634323591035158350296512424418158228818378597337036583219057957134945339865638615373495636006258875999721151833979112998935702358091763794139257877 : Int) * 1099511627776 < ((1447640003169 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9635392792477227499121750049428590210254421280784003461696165337461712478465008570598277751451755984322652832655701294011377502147200648229648560083771785527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P05AtanPositive.lo) = N3.frac (1447640003169) 1099511627776 := root129_rdn_cert (1447640003169 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1447640003171 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5109595314276952205588964608021213438914869959959138887853141532669315268564148586565566402843302562610764821303885152159295716997885665716971061303069427613317128443444330495 rfl
  have hInt17 : (19413559553251122158895740005060791446759353204679070112677946295852574468420439898413202952353360913623645426619994743856690255525493026829482103998626421049897688196882260971 : Int) * 1099511627776 ≤ (1447640003171 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9635392678991218847885448381338706942244994136441846456374344434919719417340707945906123728038732713275404247348709187701723415113055087291747291223274764386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G027082P05AtanPositive.hi) = N3.frac (1447640003171) 1099511627776 := root129_rup_cert (1447640003171 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P05AtanValue.lo = N3.frac (1447640003169) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082P05AtanValue.hi = N3.frac (1447640003171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447640003169 : Int) * 1099511627776 = (1447640003169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P05AtanPositive.lo) = q11EdgeS003G027082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1447640003171 : Int) * 1099511627776 = (1447640003171 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P05AtanPositive.hi) = q11EdgeS003G027082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P05 : EV := ⟨⟨((-99214637209 : Rat) / 274877906944), ((-396858548833 : Rat) / 1099511627776)⟩, ⟨((902941595483 : Rat) / 2199023255552), ((902941595485 : Rat) / 2199023255552)⟩, ⟨((1447640003169 : Rat) / 1099511627776), ((1447640003171 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082P05AtU_exact : edge q11EdgeS003G027082P05U q11EdgeS003G027082Y = q11EdgeS003G027082P05 := by
  refine q11Edge082_exact q11EdgeS003G027082P05U q11EdgeS003G027082Y q11EdgeS003G027082P05LogArgument q11EdgeS003G027082P05AtanArgument q11EdgeS003G027082P05LogValue q11EdgeS003G027082P05AtanValue q11EdgeS003G027082P05
    q11EdgeS003G027082P05LogArgument_exact q11EdgeS003G027082P05AtanArgument_exact q11EdgeS003G027082P05LogValue_exact q11EdgeS003G027082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P05U = N3.frac (93852929445164677) (64313861251302500) := rfl
  have hBridge5 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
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
  have hInt17 : 0 < (64313861251302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64313861251302499 rfl
  have hInt18 : (0 : Int) * 64313861251302500 ≤ (93852929445164677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93852929445164677 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P05LogValue.lo = N3.frac (902941595483) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082P05LogValue.hi = N3.frac (902941595485) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (902941595483 : Int) * (2199023255552 : Int) = (902941595483 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.lo) = N3.frac (902941595483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (902941595485 : Int) * (2199023255552 : Int) = (902941595485 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.hi) = N3.frac (902941595485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P05AtanValue.lo = N3.frac (1447640003169) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082P05AtanValue.hi = N3.frac (1447640003171) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((902941595483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1296081660069 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1296081660069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (93852929445164677 : Int) * (-1296081660069 : Int) * (141427676545958847950356480000 : Int) = (-121641060597627765671240182713 : Int) * 64313861251302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.lo) - (1 : Rat))) = N3.frac (-121641060597627765671240182713) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (1447640003169 : Int) * (1767845956824485599379456 : Int) = (882425616315575403403125 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.lo) = N3.frac (882425616315575403403125) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-121641060597627765671240182713 : Int) * 1767845956824485599379456 + (882425616315575403403125 : Int) * 141427676545958847950356480000) * (141427676545958847950356480000 : Int) = (-51047011292381733398990182713 : Int) * 141427676545958847950356480000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.lo)) = N3.frac (-51047011292381733398990182713) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((902941595485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1296081660067 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1296081660067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (64313861251302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (93852929445164677 : Int) * (-1296081660067 : Int) * (141427676545958847950356480000 : Int) = (-121641060597440059812349853359 : Int) * 64313861251302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.hi) - (1 : Rat))) = N3.frac (-121641060597440059812349853359) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (1447640003171 : Int) * (1767845956824485599379456 : Int) = (882425616316794526409375 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.hi) = N3.frac (882425616316794526409375) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (141427676545958847950356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-121641060597440059812349853359 : Int) * 1767845956824485599379456 + (882425616316794526409375 : Int) * 141427676545958847950356480000) * (141427676545958847950356480000 : Int) = (-51047011292096497699599853359 : Int) * 141427676545958847950356480000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.hi)) = N3.frac (-51047011292096497699599853359) (141427676545958847950356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (141427676545958847950356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-396858548836 : Int) * 141427676545958847950356480000 ≤ (-51047011292381733398990182713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89928100260684552274771443712 rfl
  have hInt80 : (-51047011292381733398990182713 : Int) * 1099511627776 < ((-396858548836 : Int)+1) * 141427676545958847950356480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51499576285274295675585036287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.lo))) = N3.frac (-396858548836) 1099511627776 := root129_rdn_cert (-396858548836 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (141427676545958847950356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-396858548833 : Int)-1) * 141427676545958847950356480000 < (-51047011292096497699599853359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120692715305253695183353020415 rfl
  have hInt84 : (-51047011292096497699599853359 : Int) * 1099511627776 ≤ (-396858548833 : Int) * 141427676545958847950356480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20734961240705152767003459584 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.hi))) = N3.frac (-396858548833) 1099511627776 := root129_rup_cert (-396858548833 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P05.g.lo = N3.frac (-99214637209) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-396858548836 : Int) * 274877906944 = (-99214637209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.lo))) = q11EdgeS003G027082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P05.g.hi = N3.frac (-396858548833) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-396858548833 : Int) * 1099511627776 = (-396858548833 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P05AtanValue.hi))) = q11EdgeS003G027082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P05.l.lo = N3.frac (902941595483) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902941595483 : Int) * 2199023255552 = (902941595483 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.lo) = q11EdgeS003G027082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P05.l.hi = N3.frac (902941595485) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (902941595485 : Int) * 2199023255552 = (902941595485 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P05LogValue.hi) = q11EdgeS003G027082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P05.a.lo = N3.frac (1447640003169) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1447640003169 : Int) * 1099511627776 = (1447640003169 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082P05AtanValue.lo = q11EdgeS003G027082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P05.a.hi = N3.frac (1447640003171) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1447640003171 : Int) * 1099511627776 = (1447640003171 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082P05AtanValue.hi = q11EdgeS003G027082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P05_exact : edge (q11EdgeS003G027082X - pinnedEdge 5) q11EdgeS003G027082Y = q11EdgeS003G027082P05 := by
  rw [q11EdgeS003G027082P05U_exact]
  exact q11EdgeS003G027082P05AtU_exact

end Li2Lean.P0.Q11Data
end
