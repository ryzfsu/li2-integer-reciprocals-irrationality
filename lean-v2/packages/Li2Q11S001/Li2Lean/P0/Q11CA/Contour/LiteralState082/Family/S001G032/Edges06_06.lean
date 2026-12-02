/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082P06U : Rat := ((7014180515360153576529 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082P06LogArgument : Rat := ((49604949652257206415326756863556630259687841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082P06AtanArgument : Rat := ((7014180515360153576529 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082P06U_exact : q11EdgeS001G032082X - pinnedEdge 6 = q11EdgeS001G032082P06U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (32 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (7014180515360153576529 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 6) = N3.frac (7014180515360153576529) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P06U = N3.frac (7014180515360153576529) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7014180515360153576529 : Int) * 5015492509685138605000 = (7014180515360153576529 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 6) = q11EdgeS001G032082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P06LogArgument_exact : q11EdgeS001G032082P06U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P06LogArgument := by
  have hBridge1 : q11EdgeS001G032082P06U = N3.frac (7014180515360153576529) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7014180515360153576529 : Int) * (7014180515360153576529 : Int) * (25155165114707730163477834798061346025000000 : Int) = (49198728302058029622924256863556630259687841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082P06U * q11EdgeS001G032082P06U) = N3.frac (49198728302058029622924256863556630259687841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06U ^ 2) = (q11EdgeS001G032082P06U * q11EdgeS001G032082P06U) := pow_two q11EdgeS001G032082P06U
  have hBridge8 : (q11EdgeS001G032082P06U ^ 2) = N3.frac (49198728302058029622924256863556630259687841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49198728302058029622924256863556630259687841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (49604949652257206415326756863556630259687841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P06U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (49604949652257206415326756863556630259687841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P06LogArgument = N3.frac (49604949652257206415326756863556630259687841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49604949652257206415326756863556630259687841 : Int) * 25155165114707730163477834798061346025000000 = (49604949652257206415326756863556630259687841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082P06U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P06AtanArgument_exact : q11EdgeS001G032082P06U / q11EdgeS001G032082Y = q11EdgeS001G032082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P06U = N3.frac (7014180515360153576529) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7014180515360153576529 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (7014180515360153576529 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P06U / q11EdgeS001G032082Y) = N3.frac (7014180515360153576529) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P06AtanArgument = N3.frac (7014180515360153576529) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7014180515360153576529 : Int) * 637354964050000000000 = (7014180515360153576529 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P06U / q11EdgeS001G032082Y) = q11EdgeS001G032082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P06LogK : Int := 1
def q11EdgeS001G032082P06LogDown : Rat := ((542047912319 : Rat) / 549755813888)
def q11EdgeS001G032082P06LogUp : Rat := ((1084095824639 : Rat) / 1099511627776)
def q11EdgeS001G032082P06LogY : Rat := ((-7707901569 : Rat) / 1091803726207)
theorem q11EdgeS001G032082P06LogK_exact : logRed q11EdgeS001G032082P06LogArgument = q11EdgeS001G032082P06LogK := by
  have hBridge1 : q11EdgeS001G032082P06LogArgument = N3.frac (49604949652257206415326756863556630259687841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10279088859520257402078026324791501258166239 : Int) * 49604949652257206415326756863556630259687841 + (20269939911841624535760527295088952556849209 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P06LogArgument.num = (49604949652257206415326756863556630259687841 : Int) ∧ q11EdgeS001G032082P06LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (-10279088859520257402078026324791501258166239) (20269939911841624535760527295088952556849209) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49604949652257206415326756863556630259687841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49604949652257206415326756863556630259687841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49604949652257206415326756863556630259687841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50310330229415460326955669596122692050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49604949652257206415326756863556630259687841 : Int) * 1 * (50310330229415460326955669596122692050000000 : Int) = (49604949652257206415326756863556630259687841 : Int) * 25155165114707730163477834798061346025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P06LogArgument / pow2z (1 : Int)) = N3.frac (49604949652257206415326756863556630259687841) (50310330229415460326955669596122692050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50310330229415460326955669596122692050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50310330229415460326955669596122692049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49604949652257206415326756863556630259687841 : Int) * 3 ≤ (4 : Int) * 50310330229415460326955669596122692050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52426471960890222061842407793820877420936477 rfl
  have hBridge42 : (q11EdgeS001G032082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50310330229415460326955669596122692050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50310330229415460326955669596122692049999999 rfl
  have hInt45 : (2 : Int) * 50310330229415460326955669596122692050000000 ≤ (49604949652257206415326756863556630259687841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48194188497940698592068931398424506679063523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49604949652257206415326756863556630259687841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G032082P06LogDown_exact : rdn (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK) = q11EdgeS001G032082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogArgument = N3.frac (49604949652257206415326756863556630259687841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50310330229415460326955669596122692050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49604949652257206415326756863556630259687841 : Int) * 1 * (50310330229415460326955669596122692050000000 : Int) = (49604949652257206415326756863556630259687841 : Int) * 25155165114707730163477834798061346025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK) = N3.frac (49604949652257206415326756863556630259687841) (50310330229415460326955669596122692050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50310330229415460326955669596122692050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084095824638 : Int) * 50310330229415460326955669596122692050000000 ≤ (49604949652257206415326756863556630259687841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31592990484972623098036624217478923645071616 rfl
  have hInt18 : (49604949652257206415326756863556630259687841 : Int) * 1099511627776 < ((1084095824638 : Int)+1) * 50310330229415460326955669596122692050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18717339744442837228919045378643768404928383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK)) = N3.frac (1084095824638) 1099511627776 := root129_rdn_cert (1084095824638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P06LogDown = N3.frac (542047912319) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084095824638 : Int) * 549755813888 = (542047912319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK)) = q11EdgeS001G032082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P06LogUp_exact : rup (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK) = q11EdgeS001G032082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogArgument = N3.frac (49604949652257206415326756863556630259687841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50310330229415460326955669596122692050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49604949652257206415326756863556630259687841 : Int) * 1 * (50310330229415460326955669596122692050000000 : Int) = (49604949652257206415326756863556630259687841 : Int) * 25155165114707730163477834798061346025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK) = N3.frac (49604949652257206415326756863556630259687841) (50310330229415460326955669596122692050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50310330229415460326955669596122692050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084095824639 : Int)-1) * 50310330229415460326955669596122692050000000 < (49604949652257206415326756863556630259687841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31592990484972623098036624217478923645071615 rfl
  have hInt18 : (49604949652257206415326756863556630259687841 : Int) * 1099511627776 ≤ (1084095824639 : Int) * 50310330229415460326955669596122692050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18717339744442837228919045378643768404928384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK)) = N3.frac (1084095824639) 1099511627776 := root129_rup_cert (1084095824639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P06LogUp = N3.frac (1084095824639) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084095824639 : Int) * 1099511627776 = (1084095824639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P06LogArgument / pow2z q11EdgeS001G032082P06LogK)) = q11EdgeS001G032082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P06LogY_exact : logCoordinate q11EdgeS001G032082P06LogDown = q11EdgeS001G032082P06LogY := by
  have hBridge1 : q11EdgeS001G032082P06LogDown = N3.frac (542047912319) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542047912319 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7707901569 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P06LogDown - (1 : Rat)) = N3.frac (-7707901569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542047912319 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1091803726207 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P06LogDown + (1 : Rat)) = N3.frac (1091803726207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7707901569 : Int) * 549755813888 * (1091803726207 : Int) = (-7707901569 : Int) * 549755813888 * (1091803726207 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P06LogDown - (1 : Rat)) / (q11EdgeS001G032082P06LogDown + (1 : Rat))) = N3.frac (-7707901569) (1091803726207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P06LogDown = ((q11EdgeS001G032082P06LogDown - (1 : Rat)) / (q11EdgeS001G032082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P06LogDown = N3.frac (-7707901569) (1091803726207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt23 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7707901569 : Int) * 1091803726207 = (-7707901569 : Int) * 1091803726207 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P06LogDown = q11EdgeS001G032082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P06LogH0 : Rat := ((926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268 : Rat) / 926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865)
def q11EdgeS001G032082P06LogH1 : Rat := ((777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769 : Rat) / 2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155)
def q11EdgeS001G032082P06LogH2 : Rat := ((130428836336490000254125556980095650981234305602920809535278067158599959648 : Rat) / 652120965001229006519068729215448465035832263507871370571252149583058548865)
def q11EdgeS001G032082P06LogH3 : Rat := ((15631037665547194409242597389553601387844823153975 : Rat) / 109413022100638001044946026757698305407132687577677)
def q11EdgeS001G032082P06LogH4 : Rat := ((13112923847873764538631188 : Rat) / 118011502279389492042078051)
def q11EdgeS001G032082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P06LogP1 : Rat := ((59411746597392661761 : Rat) / 1192035376559489818606849)
def q11EdgeS001G032082P06LogP2 : Rat := ((3529755633752798522494881737892551621121 : Rat) / 1420948338969324688895402944905172797495229708801)
def q11EdgeS001G032082P06LogP3 : Rat := ((209708947263240406021110962947676288104470034823569776654081 : Rat) / 1693820688314880536413165530429736272820343541578886676808447141774178049)
def q11EdgeS001G032082P06LogP4 : Rat := ((12459174834009620340147477671460604232735779494062737729365701130719725133296641 : Rat) / 2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601)
def q11EdgeS001G032082P06LogP5 : Rat := ((740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801 : Rat) / 2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249)
def q11EdgeS001G032082P06LogP6 : Rat := ((43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561 : Rat) / 2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401)
theorem q11EdgeS001G032082P06LogH6_exact : hsum (q11EdgeS001G032082P06LogY ^ 2) 6 0 = q11EdgeS001G032082P06LogH6 := by
  have hBridge1 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt2 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge6 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge8 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P06LogH5_exact : hsum (q11EdgeS001G032082P06LogY ^ 2) 5 1 = q11EdgeS001G032082P06LogH5 := by
  have hBridge1 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt2 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge6 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge8 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59411746597392661761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1192035376559489818606849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH6)) = q11EdgeS001G032082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 5 0 q11EdgeS001G032082P06LogH6 q11EdgeS001G032082P06LogH5 q11EdgeS001G032082P06LogH6_exact hBridge32
theorem q11EdgeS001G032082P06LogH4_exact : hsum (q11EdgeS001G032082P06LogY ^ 2) 4 2 = q11EdgeS001G032082P06LogH4 := by
  have hBridge1 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt2 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge6 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge8 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogH4 = N3.frac (13112923847873764538631188) (118011502279389492042078051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13112389142154388004675339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59411746597392661761 : Int) * (1 : Int) * (13112389142154388004675339 : Int) = (59411746597392661761 : Int) * 1192035376559489818606849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH5) = N3.frac (59411746597392661761) (13112389142154388004675339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13112389142154388004675339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118011502279389492042078051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13112389142154388004675339 + (59411746597392661761 : Int) * 9) * (118011502279389492042078051 : Int) = (13112923847873764538631188 : Int) * 9 * 13112389142154388004675339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH5)) = N3.frac (13112923847873764538631188) (118011502279389492042078051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118011502279389492042078051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118011502279389492042078051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13112923847873764538631188 : Int) * 118011502279389492042078051 = (13112923847873764538631188 : Int) * 118011502279389492042078051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH5)) = q11EdgeS001G032082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 4 1 q11EdgeS001G032082P06LogH5 q11EdgeS001G032082P06LogH4 q11EdgeS001G032082P06LogH5_exact hBridge32
theorem q11EdgeS001G032082P06LogH3_exact : hsum (q11EdgeS001G032082P06LogY ^ 2) 3 3 = q11EdgeS001G032082P06LogH3 := by
  have hBridge1 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt2 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge6 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge8 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogH3 = N3.frac (15631037665547194409242597389553601387844823153975) (109413022100638001044946026757698305407132687577677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P06LogH4 = N3.frac (13112923847873764538631188) (118011502279389492042078051) := rfl
  have hInt19 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118011502279389492042078051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15630431728662571577849432393956900772447526796811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59411746597392661761 : Int) * (13112923847873764538631188 : Int) * (15630431728662571577849432393956900772447526796811 : Int) = (86562412088975913309285085242945056756622452 : Int) * 1192035376559489818606849 * 118011502279389492042078051 := rfl
  have hBridge23 : ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH4) = N3.frac (86562412088975913309285085242945056756622452) (15630431728662571577849432393956900772447526796811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15630431728662571577849432393956900772447526796811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109413022100638001044946026757698305407132687577677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15630431728662571577849432393956900772447526796811 + (86562412088975913309285085242945056756622452 : Int) * 7) * (109413022100638001044946026757698305407132687577677 : Int) = (15631037665547194409242597389553601387844823153975 : Int) * 7 * 15630431728662571577849432393956900772447526796811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH4)) = N3.frac (15631037665547194409242597389553601387844823153975) (109413022100638001044946026757698305407132687577677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109413022100638001044946026757698305407132687577677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109413022100638001044946026757698305407132687577677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15631037665547194409242597389553601387844823153975 : Int) * 109413022100638001044946026757698305407132687577677 = (15631037665547194409242597389553601387844823153975 : Int) * 109413022100638001044946026757698305407132687577677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH4)) = q11EdgeS001G032082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 3 2 q11EdgeS001G032082P06LogH4 q11EdgeS001G032082P06LogH3 q11EdgeS001G032082P06LogH4_exact hBridge32
theorem q11EdgeS001G032082P06LogH2_exact : hsum (q11EdgeS001G032082P06LogY ^ 2) 2 4 = q11EdgeS001G032082P06LogH2 := by
  have hBridge1 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt2 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge6 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge8 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogH2 = N3.frac (130428836336490000254125556980095650981234305602920809535278067158599959648) (652120965001229006519068729215448465035832263507871370571252149583058548865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P06LogH3 = N3.frac (15631037665547194409242597389553601387844823153975) (109413022100638001044946026757698305407132687577677) := rfl
  have hInt19 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109413022100638001044946026757698305407132687577677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130424193000245801303813745843089693007166452701574274114250429916611709773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59411746597392661761 : Int) * (15631037665547194409242597389553601387844823153975 : Int) * (130424193000245801303813745843089693007166452701574274114250429916611709773 : Int) = (928667248839790062362227401191594813570580269307084205527448397649975 : Int) * 1192035376559489818606849 * 109413022100638001044946026757698305407132687577677 := rfl
  have hBridge23 : ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH3) = N3.frac (928667248839790062362227401191594813570580269307084205527448397649975) (130424193000245801303813745843089693007166452701574274114250429916611709773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130424193000245801303813745843089693007166452701574274114250429916611709773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (652120965001229006519068729215448465035832263507871370571252149583058548865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130424193000245801303813745843089693007166452701574274114250429916611709773 + (928667248839790062362227401191594813570580269307084205527448397649975 : Int) * 5) * (652120965001229006519068729215448465035832263507871370571252149583058548865 : Int) = (130428836336490000254125556980095650981234305602920809535278067158599959648 : Int) * 5 * 130424193000245801303813745843089693007166452701574274114250429916611709773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH3)) = N3.frac (130428836336490000254125556980095650981234305602920809535278067158599959648) (652120965001229006519068729215448465035832263507871370571252149583058548865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (652120965001229006519068729215448465035832263507871370571252149583058548865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (652120965001229006519068729215448465035832263507871370571252149583058548865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130428836336490000254125556980095650981234305602920809535278067158599959648 : Int) * 652120965001229006519068729215448465035832263507871370571252149583058548865 = (130428836336490000254125556980095650981234305602920809535278067158599959648 : Int) * 652120965001229006519068729215448465035832263507871370571252149583058548865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH3)) = q11EdgeS001G032082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 2 3 q11EdgeS001G032082P06LogH3 q11EdgeS001G032082P06LogH2 q11EdgeS001G032082P06LogH3_exact hBridge32
theorem q11EdgeS001G032082P06LogH1_exact : hsum (q11EdgeS001G032082P06LogY ^ 2) 1 5 = q11EdgeS001G032082P06LogH1 := by
  have hBridge1 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt2 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge6 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge8 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogH1 = N3.frac (777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769) (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P06LogH2 = N3.frac (130428836336490000254125556980095650981234305602920809535278067158599959648) (652120965001229006519068729215448465035832263507871370571252149583058548865) := rfl
  have hInt19 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (652120965001229006519068729215448465035832263507871370571252149583058548865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (777351260077577899666325485923884694242944049450479370325614658884858095088432647350152453890176385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59411746597392661761 : Int) * (130428836336490000254125556980095650981234305602920809535278067158599959648 : Int) * (777351260077577899666325485923884694242944049450479370325614658884858095088432647350152453890176385 : Int) = (7749004973416344136083640147181602777637757167026721279559696909774356489376573444305912620128 : Int) * 1192035376559489818606849 * 652120965001229006519068729215448465035832263507871370571252149583058548865 := rfl
  have hBridge23 : ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH2) = N3.frac (7749004973416344136083640147181602777637757167026721279559696909774356489376573444305912620128) (777351260077577899666325485923884694242944049450479370325614658884858095088432647350152453890176385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (777351260077577899666325485923884694242944049450479370325614658884858095088432647350152453890176385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 777351260077577899666325485923884694242944049450479370325614658884858095088432647350152453890176385 + (7749004973416344136083640147181602777637757167026721279559696909774356489376573444305912620128 : Int) * 3) * (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 : Int) = (777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769 : Int) * 3 * 777351260077577899666325485923884694242944049450479370325614658884858095088432647350152453890176385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH2)) = N3.frac (777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769) (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769 : Int) * 2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 = (777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769 : Int) * 2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH2)) = q11EdgeS001G032082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 1 4 q11EdgeS001G032082P06LogH2 q11EdgeS001G032082P06LogH1 q11EdgeS001G032082P06LogH2_exact hBridge32
theorem q11EdgeS001G032082P06LogH0_exact : hsum (q11EdgeS001G032082P06LogY ^ 2) 0 6 = q11EdgeS001G032082P06LogH0 := by
  have hBridge1 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt2 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge6 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge8 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P06LogH0 = N3.frac (926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268) (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P06LogH1 = N3.frac (777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769) (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155) := rfl
  have hInt19 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59411746597392661761 : Int) * (777374507092498148698733736844326239051276962721980450489453337975587418157900777070485371628036769 : Int) * (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) = (15395059075550841497697413793709092533097305440795499755982816844652719573145166610468129867382686355858276482562763403 : Int) * 1192035376559489818606849 * 2332053780232733698998976457771654082728832148351438110976843976654574285265297942050457361670529155 := rfl
  have hBridge23 : ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH1) = N3.frac (15395059075550841497697413793709092533097305440795499755982816844652719573145166610468129867382686355858276482562763403) (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 + (15395059075550841497697413793709092533097305440795499755982816844652719573145166610468129867382686355858276482562763403 : Int) * 1) * (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) = (926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268 : Int) * 1 * 926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH1)) = N3.frac (926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268) (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268 : Int) * 926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 = (926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268 : Int) * 926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P06LogY ^ 2) * q11EdgeS001G032082P06LogH1)) = q11EdgeS001G032082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 0 5 q11EdgeS001G032082P06LogH1 q11EdgeS001G032082P06LogH0 q11EdgeS001G032082P06LogH1_exact hBridge32
theorem q11EdgeS001G032082P06LogP0_exact : (q11EdgeS001G032082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P06LogP0 := by
  have hBridge1 : q11EdgeS001G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P06LogP1_exact : (q11EdgeS001G032082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P06LogP1 := by
  have hBridge1 : q11EdgeS001G032082P06LogP1 = N3.frac (59411746597392661761) (1192035376559489818606849) := rfl
  have hBridge2 : q11EdgeS001G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt4 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge8 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge10 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (59411746597392661761 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1 * 1192035376559489818606849 := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogP0 * (q11EdgeS001G032082P06LogY ^ 2)) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59411746597392661761 : Int) * 1192035376559489818606849 = (59411746597392661761 : Int) * 1192035376559489818606849 := rfl
  have hBridge19 : (q11EdgeS001G032082P06LogP0 * (q11EdgeS001G032082P06LogY ^ 2)) = q11EdgeS001G032082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 0 q11EdgeS001G032082P06LogP0 q11EdgeS001G032082P06LogP1 q11EdgeS001G032082P06LogP0_exact hBridge19
theorem q11EdgeS001G032082P06LogP2_exact : (q11EdgeS001G032082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P06LogP2 := by
  have hBridge1 : q11EdgeS001G032082P06LogP2 = N3.frac (3529755633752798522494881737892551621121) (1420948338969324688895402944905172797495229708801) := rfl
  have hBridge2 : q11EdgeS001G032082P06LogP1 = N3.frac (59411746597392661761) (1192035376559489818606849) := rfl
  have hBridge3 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt4 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge8 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge10 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge9.trans hBridge8
  have hInt11 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1420948338969324688895402944905172797495229708801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59411746597392661761 : Int) * (59411746597392661761 : Int) * (1420948338969324688895402944905172797495229708801 : Int) = (3529755633752798522494881737892551621121 : Int) * 1192035376559489818606849 * 1192035376559489818606849 := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogP1 * (q11EdgeS001G032082P06LogY ^ 2)) = N3.frac (3529755633752798522494881737892551621121) (1420948338969324688895402944905172797495229708801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1420948338969324688895402944905172797495229708801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1420948338969324688895402944905172797495229708801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3529755633752798522494881737892551621121 : Int) * 1420948338969324688895402944905172797495229708801 = (3529755633752798522494881737892551621121 : Int) * 1420948338969324688895402944905172797495229708801 := rfl
  have hBridge19 : (q11EdgeS001G032082P06LogP1 * (q11EdgeS001G032082P06LogY ^ 2)) = q11EdgeS001G032082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 1 q11EdgeS001G032082P06LogP1 q11EdgeS001G032082P06LogP2 q11EdgeS001G032082P06LogP1_exact hBridge19
theorem q11EdgeS001G032082P06LogP3_exact : (q11EdgeS001G032082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P06LogP3 := by
  have hBridge1 : q11EdgeS001G032082P06LogP3 = N3.frac (209708947263240406021110962947676288104470034823569776654081) (1693820688314880536413165530429736272820343541578886676808447141774178049) := rfl
  have hBridge2 : q11EdgeS001G032082P06LogP2 = N3.frac (3529755633752798522494881737892551621121) (1420948338969324688895402944905172797495229708801) := rfl
  have hBridge3 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt4 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge8 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge10 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge9.trans hBridge8
  have hInt11 : (1420948338969324688895402944905172797495229708801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1693820688314880536413165530429736272820343541578886676808447141774178049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3529755633752798522494881737892551621121 : Int) * (59411746597392661761 : Int) * (1693820688314880536413165530429736272820343541578886676808447141774178049 : Int) = (209708947263240406021110962947676288104470034823569776654081 : Int) * 1420948338969324688895402944905172797495229708801 * 1192035376559489818606849 := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogP2 * (q11EdgeS001G032082P06LogY ^ 2)) = N3.frac (209708947263240406021110962947676288104470034823569776654081) (1693820688314880536413165530429736272820343541578886676808447141774178049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1693820688314880536413165530429736272820343541578886676808447141774178049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1693820688314880536413165530429736272820343541578886676808447141774178049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209708947263240406021110962947676288104470034823569776654081 : Int) * 1693820688314880536413165530429736272820343541578886676808447141774178049 = (209708947263240406021110962947676288104470034823569776654081 : Int) * 1693820688314880536413165530429736272820343541578886676808447141774178049 := rfl
  have hBridge19 : (q11EdgeS001G032082P06LogP2 * (q11EdgeS001G032082P06LogY ^ 2)) = q11EdgeS001G032082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 2 q11EdgeS001G032082P06LogP2 q11EdgeS001G032082P06LogP3 q11EdgeS001G032082P06LogP2_exact hBridge19
theorem q11EdgeS001G032082P06LogP4_exact : (q11EdgeS001G032082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P06LogP4 := by
  have hBridge1 : q11EdgeS001G032082P06LogP4 = N3.frac (12459174834009620340147477671460604232735779494062737729365701130719725133296641) (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601) := rfl
  have hBridge2 : q11EdgeS001G032082P06LogP3 = N3.frac (209708947263240406021110962947676288104470034823569776654081) (1693820688314880536413165530429736272820343541578886676808447141774178049) := rfl
  have hBridge3 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt4 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge8 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge10 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge9.trans hBridge8
  have hInt11 : (1693820688314880536413165530429736272820343541578886676808447141774178049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209708947263240406021110962947676288104470034823569776654081 : Int) * (59411746597392661761 : Int) * (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 : Int) = (12459174834009620340147477671460604232735779494062737729365701130719725133296641 : Int) * 1693820688314880536413165530429736272820343541578886676808447141774178049 * 1192035376559489818606849 := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogP3 * (q11EdgeS001G032082P06LogY ^ 2)) = N3.frac (12459174834009620340147477671460604232735779494062737729365701130719725133296641) (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12459174834009620340147477671460604232735779494062737729365701130719725133296641 : Int) * 2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 = (12459174834009620340147477671460604232735779494062737729365701130719725133296641 : Int) * 2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 := rfl
  have hBridge19 : (q11EdgeS001G032082P06LogP3 * (q11EdgeS001G032082P06LogY ^ 2)) = q11EdgeS001G032082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 3 q11EdgeS001G032082P06LogP3 q11EdgeS001G032082P06LogP4 q11EdgeS001G032082P06LogP3_exact hBridge19
theorem q11EdgeS001G032082P06LogP5_exact : (q11EdgeS001G032082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P06LogP5 := by
  have hBridge1 : q11EdgeS001G032082P06LogP5 = N3.frac (740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801) (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249) := rfl
  have hBridge2 : q11EdgeS001G032082P06LogP4 = N3.frac (12459174834009620340147477671460604232735779494062737729365701130719725133296641) (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601) := rfl
  have hBridge3 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt4 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge8 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge10 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge9.trans hBridge8
  have hInt11 : (2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12459174834009620340147477671460604232735779494062737729365701130719725133296641 : Int) * (59411746597392661761 : Int) * (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 : Int) = (740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801 : Int) * 2019094182019682856276170093308791413618036492079167195650947165934696350879045837273123256857601 * 1192035376559489818606849 := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogP4 * (q11EdgeS001G032082P06LogY ^ 2)) = N3.frac (740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801) (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801 : Int) * 2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 = (740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801 : Int) * 2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 := rfl
  have hBridge19 : (q11EdgeS001G032082P06LogP4 * (q11EdgeS001G032082P06LogY ^ 2)) = q11EdgeS001G032082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 4 q11EdgeS001G032082P06LogP4 q11EdgeS001G032082P06LogP5 q11EdgeS001G032082P06LogP4_exact hBridge19
theorem q11EdgeS001G032082P06LogP6_exact : (q11EdgeS001G032082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P06LogP6 := by
  have hBridge1 : q11EdgeS001G032082P06LogP6 = N3.frac (43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561) (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401) := rfl
  have hBridge2 : q11EdgeS001G032082P06LogP5 = N3.frac (740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801) (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249) := rfl
  have hBridge3 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hInt4 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge8 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge10 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge9.trans hBridge8
  have hInt11 : (2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740221338050791342639947989239236765125987643656674325020992564762850559467900180791556895790444801 : Int) * (59411746597392661761 : Int) * (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 : Int) = (43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561 : Int) * 2406831693572907730630254895957437341728463920976775808868065892769169510975932033093988337526790421067160010707396309249 * 1192035376559489818606849 := rfl
  have hBridge15 : (q11EdgeS001G032082P06LogP5 * (q11EdgeS001G032082P06LogY ^ 2)) = N3.frac (43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561) (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561 : Int) * 2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 = (43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561 : Int) * 2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 := rfl
  have hBridge19 : (q11EdgeS001G032082P06LogP5 * (q11EdgeS001G032082P06LogY ^ 2)) = q11EdgeS001G032082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06LogY ^ 2) 5 q11EdgeS001G032082P06LogP5 q11EdgeS001G032082P06LogP6 q11EdgeS001G032082P06LogP5_exact hBridge19
def q11EdgeS001G032082P06LogPositive : QI := ⟨((746598491437 : Rat) / 1099511627776), ((746598491439 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P06LogPositive_exact : logPos q11EdgeS001G032082P06LogArgument q11EdgeS001G032082P06LogK = q11EdgeS001G032082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P06LogArgument q11EdgeS001G032082P06LogK q11EdgeS001G032082P06LogDown q11EdgeS001G032082P06LogUp q11EdgeS001G032082P06LogY q11EdgeS001G032082P06LogH0 q11EdgeS001G032082P06LogP6 q11EdgeS001G032082P06LogPositive
    q11EdgeS001G032082P06LogDown_exact q11EdgeS001G032082P06LogUp_exact q11EdgeS001G032082P06LogY_exact q11EdgeS001G032082P06LogH0_exact q11EdgeS001G032082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P06LogDown = N3.frac (542047912319) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G032082P06LogUp = N3.frac (1084095824639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P06LogY = N3.frac (-7707901569) (1091803726207) := rfl
  have hBridge7 : q11EdgeS001G032082P06LogH0 = N3.frac (926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268) (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865) := rfl
  have hBridge8 : q11EdgeS001G032082P06LogP6 = N3.frac (43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561) (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542047912319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542047912318 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1091803726207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091803726206 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7707901569 : Int) * 1 < (0 : Int) * 1091803726207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7707901568 rfl
  have hBridge16 : q11EdgeS001G032082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082P06LogY) = N3.frac (7707901569) (1091803726207) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7707901569) (1091803726207))
  have hInt18 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7707901569 : Int) * (926645597084645027134145832357407085657991706881499481913961351532974914445306977907795978077681694797212462398830141824268 : Int) * (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 : Int) = (-7142493051675677230455330234702469044314951674860897953717309824486377898290622419702148956756852339210013075750296353931767839476492 : Int) * 1091803726207 * 926630202025569476292648134943613376565458609576058686414205368716130261725733832741185509947814312110856604122347579060865 := rfl
  have hBridge22 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0) = N3.frac (-7142493051675677230455330234702469044314951674860897953717309824486377898290622419702148956756852339210013075750296353931767839476492) (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7142493051675677230455330234702469044314951674860897953717309824486377898290622419702148956756852339210013075750296353931767839476492 : Int) * (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 : Int) = (-14284986103351354460910660469404938088629903349721795907434619648972755796581244839404297913513704678420026151500592707863535678952984 : Int) * 1 * 1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) = N3.frac (-14284986103351354460910660469404938088629903349721795907434619648972755796581244839404297913513704678420026151500592707863535678952984) (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3132416033275874518653603623191915602301349281792402073170363593324054234545023157986376468727664401567992617058013434510351512216053132117059402950653531007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7707901569 : Int) * (43977842562256545778374790981985773865754272422773783160925697182977818140934252144938966077771673635560861739533954561 : Int) * (3132416033275874518653603623191915602301349281792402073170363593324054234545023157986376468727664401567992617058013434510351512216053132117059402950653531007 : Int) = (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209 : Int) * 1091803726207 * 2869028524163495677749463934232604522101805087370922216549188342391105054417138352687787795405721419858030676062559145878388190277367469553446401 := rfl
  have hBridge32 : ((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) = N3.frac (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209) (3132416033275874518653603623191915602301349281792402073170363593324054234545023157986376468727664401567992617058013434510351512216053132117059402950653531007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1091803726207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7707901569 : Int) * (-7707901569 : Int) * (1192035376559489818606849 : Int) = (59411746597392661761 : Int) * 1091803726207 * 1091803726207 := rfl
  have hBridge37 : (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) = N3.frac (59411746597392661761) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082P06LogY ^ 2) = (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogY) := pow_two q11EdgeS001G032082P06LogY
  have hBridge39 : (q11EdgeS001G032082P06LogY ^ 2) = N3.frac (59411746597392661761) (1192035376559489818606849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1192035376559489818606849 - (59411746597392661761 : Int) * 1) * (1192035376559489818606849 : Int) = (1191975964812892425945088 : Int) * 1 * 1192035376559489818606849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2)) = N3.frac (1191975964812892425945088) (1192035376559489818606849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3132416033275874518653603623191915602301349281792402073170363593324054234545023157986376468727664401567992617058013434510351512216053132117059402950653531007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1192035376559489818606849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3132259911812312142139567618470154370476112704879915459882328363801363799503404184039048089038992844101550607237495216019180842705544779949768147996753526784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1191975964812892425945088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209 : Int) * 1192035376559489818606849 * (3132259911812312142139567618470154370476112704879915459882328363801363799503404184039048089038992844101550607237495216019180842705544779949768147996753526784 : Int) = (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209 : Int) * 3132416033275874518653603623191915602301349281792402073170363593324054234545023157986376468727664401567992617058013434510351512216053132117059402950653531007 * (1191975964812892425945088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))) = N3.frac (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209) (3132259911812312142139567618470154370476112704879915459882328363801363799503404184039048089038992844101550607237495216019180842705544779949768147996753526784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3132259911812312142139567618470154370476112704879915459882328363801363799503404184039048089038992844101550607237495216019180842705544779949768147996753526784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209 : Int) * (1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 : Int) = (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209 : Int) * 1 * 3132259911812312142139567618470154370476112704879915459882328363801363799503404184039048089038992844101550607237495216019180842705544779949768147996753526784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2)))) = N3.frac (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209) (1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G032082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G032082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G032082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1084095824639 : Int) * 549755813888 - (542047912319 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G032082P06LogUp - q11EdgeS001G032082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084095824638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542047912319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1084095824638 : Int) = (1 : Int) * 1099511627776 * (542047912319 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082P06LogUp - q11EdgeS001G032082P06LogDown) / q11EdgeS001G032082P06LogDown) = N3.frac (1) (1084095824638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14284986103351354460910660469404938088629903349721795907434619648972755796581244839404297913513704678420026151500592707863535678952984 : Int) * 1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 - (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209 : Int) * 1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055) * (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) = (-8513680046440495686197418596558100932755250211508154406013484574772281606910417332390040835753616533367230036070253432187396903163905584053158426708302261761 : Int) * 1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 * 1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) = N3.frac (-8513680046440495686197418596558100932755250211508154406013484574772281606910417332390040835753616533367230036070253432187396903163905584053158426708302261761) (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8513680046440495686197418596558100932755250211508154406013484574772281606910417332390040835753616533367230036070253432187396903163905584053158426708302261761 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920) * (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 : Int) = (39045941050947815924899067343879662943313909090074221946711084907457301820368855833705787857348799943514924892392270904986332581560545461563376761621320839868562196913855439 : Int) * 602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) + ((q11EdgeS001G032082P06LogK : Rat) * L2.lo)) = N3.frac (39045941050947815924899067343879662943313909090074221946711084907457301820368855833705787857348799943514924892392270904986332581560545461563376761621320839868562196913855439) (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14284986103351354460910660469404938088629903349721795907434619648972755796581244839404297913513704678420026151500592707863535678952984 : Int) * 1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 + (338976881686852209385655377680095197115526551775951474558164960809093604540703785233816672040094059239295500397145837689506606209 : Int) * 1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055) * (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) = (-8513680046440495686197418335545902033879048984553513592340182795816836739427781922603021012751541037025315406031415961314971288906370278250863405788215480831 : Int) * 1011698307387461953307474781730966048370936761782970086403939148981215367377750352848314036795659132077957728039433363739057936648589055 * 1566129955906156071069783809235077185238056352439957729941164181900681899751702092019524044519496422050775303618747608009590421352772389974884073998376763392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) = N3.frac (-8513680046440495686197418335545902033879048984553513592340182795816836739427781922603021012751541037025315406031415961314971288906370278250863405788215480831) (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084095824638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8513680046440495686197418335545902033879048984553513592340182795816836739427781922603021012751541037025315406031415961314971288906370278250863405788215480831 : Int) * 1084095824638 + (1 : Int) * 602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920) * (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) = (-8513680045884308659810512186438716981734506591178854076341206901947881489450387782286852943178936974718103040330478621871793241465662935434232386809841684991 : Int) * 602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 * 1084095824638 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) + ((q11EdgeS001G032082P06LogUp - q11EdgeS001G032082P06LogDown) / q11EdgeS001G032082P06LogDown)) = N3.frac (-8513680045884308659810512186438716981734506591178854076341206901947881489450387782286852943178936974718103040330478621871793241465662935434232386809841684991) (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8513680045884308659810512186438716981734506591178854076341206901947881489450387782286852943178936974718103040330478621871793241465662935434232386809841684991 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920) * (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 : Int) = (39045941051000858053174925883760725836073481156084201675980964188359571550315695906350493670182498680094499835255714368579353226090981069254437624364629665066767226257400881 : Int) * 602960033023870087361866766555504716316651695689383726027348210031762531404405305427516757140006122489548491893217829083692312220817370140330368489375053905920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) + ((q11EdgeS001G032082P06LogUp - q11EdgeS001G032082P06LogDown) / q11EdgeS001G032082P06LogDown)) + ((q11EdgeS001G032082P06LogK : Rat) * L2.hi)) = N3.frac (39045941051000858053174925883760725836073481156084201675980964188359571550315695906350493670182498680094499835255714368579353226090981069254437624364629665066767226257400881) (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746598491437 : Int) * 57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 ≤ (39045941050947815924899067343879662943313909090074221946711084907457301820368855833705787857348799943514924892392270904986332581560545461563376761621320839868562196913855439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6195974262061209755117154557404381590614347132469565744604751793259392294943117415566590536028472577526648536663276335774623556788149729527035141310355017451837382841073664 rfl
  have hInt115 : (39045941050947815924899067343879662943313909090074221946711084907457301820368855833705787857348799943514924892392270904986332581560545461563376761621320839868562196913855439 : Int) * 1099511627776 < ((746598491437 : Int)+1) * 57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51306775469371713310246421049466719437508716497575726730842732226188175778749710326773188091367741191389337704984236966426868010901495097393509338953836982548162617158926335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) + ((q11EdgeS001G032082P06LogK : Rat) * L2.lo))) = N3.frac (746598491437) 1099511627776 := root129_rdn_cert (746598491437 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746598491439 : Int)-1) * 57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 < (39045941051000858053174925883760725836073481156084201675980964188359571550315695906350493670182498680094499835255714368579353226090981069254437624364629665066767226257400881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7013661331920906238291653605641687466303417092713033421028208520673886442376867250656100952035338790577579434725285494005058175848579021788889906990820664363331035286470655 rfl
  have hInt119 : (39045941051000858053174925883760725836073481156084201675980964188359571550315695906350493670182498680094499835255714368579353226090981069254437624364629665066767226257400881 : Int) * 1099511627776 ≤ (746598491439 : Int) * 57502749731432923065363575606871101028123063630045292475447484019447568073692827742339778627396213768915986241647513302201491567689644826920544480264192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50489088399512016827071922001229413561819646537332259054419275498773681631315960491683677675360874978338406806922227808196433391841065805131654573273371335636668964713529344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) + ((q11EdgeS001G032082P06LogUp - q11EdgeS001G032082P06LogDown) / q11EdgeS001G032082P06LogDown)) + ((q11EdgeS001G032082P06LogK : Rat) * L2.hi))) = N3.frac (746598491439) 1099511627776 := root129_rup_cert (746598491439 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082P06LogPositive.lo = N3.frac (746598491437) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G032082P06LogPositive.hi = N3.frac (746598491439) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746598491437 : Int) * 1099511627776 = (746598491437 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) + ((q11EdgeS001G032082P06LogK : Rat) * L2.lo))) = q11EdgeS001G032082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746598491439 : Int) * 1099511627776 = (746598491439 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082P06LogY * q11EdgeS001G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P06LogY) * q11EdgeS001G032082P06LogP6) / ((1 : Rat) - (q11EdgeS001G032082P06LogY ^ 2))))) + ((q11EdgeS001G032082P06LogUp - q11EdgeS001G032082P06LogDown) / q11EdgeS001G032082P06LogDown)) + ((q11EdgeS001G032082P06LogK : Rat) * L2.hi))) = q11EdgeS001G032082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082P06LogValue : QI := ⟨((746598491437 : Rat) / 1099511627776), ((746598491439 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P06LogValue_exact : logI q11EdgeS001G032082P06LogArgument = q11EdgeS001G032082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P06LogArgument q11EdgeS001G032082P06LogK q11EdgeS001G032082P06LogPositive q11EdgeS001G032082P06LogValue q11EdgeS001G032082P06LogK_exact q11EdgeS001G032082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P06LogArgument = N3.frac (49604949652257206415326756863556630259687841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (49604949652257206415326756863556630259687841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49604949652257206415326756863556630259687840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P06LogPositive.lo = N3.frac (746598491437) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082P06LogPositive.hi = N3.frac (746598491439) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082P06LogValue.lo = N3.frac (746598491437) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082P06LogValue.hi = N3.frac (746598491439) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746598491437 : Int) * 1099511627776 = (746598491437 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082P06LogPositive.lo = q11EdgeS001G032082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746598491439 : Int) * 1099511627776 = (746598491439 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082P06LogPositive.hi = q11EdgeS001G032082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P06AtanMagnitude : Rat := ((7014180515360153576529 : Rat) / 637354964050000000000)
def q11EdgeS001G032082P06AtanReduced : Rat := ((637354964050000000000 : Rat) / 7014180515360153576529)
def q11EdgeS001G032082P06AtanRatio : Rat := ((637354964050000000000 : Rat) / 7014180515360153576529)
def q11EdgeS001G032082P06AtanDown : Rat := ((99908919147 : Rat) / 1099511627776)
def q11EdgeS001G032082P06AtanUp : Rat := ((24977229787 : Rat) / 274877906944)
def q11EdgeS001G032082P06AtanIndex : Nat := 0
theorem q11EdgeS001G032082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P06AtanArgument = q11EdgeS001G032082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P06AtanArgument = N3.frac (7014180515360153576529) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (7014180515360153576529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7014180515360153576529 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P06AtanMagnitude = N3.frac (7014180515360153576529) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7014180515360153576529 : Int) * 637354964050000000000 = (7014180515360153576529 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082P06AtanArgument = q11EdgeS001G032082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P06AtanMagnitude = q11EdgeS001G032082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P06AtanMagnitude = N3.frac (7014180515360153576529) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (7014180515360153576529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6376825551310153576528 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (7014180515360153576529 : Int) = (637354964050000000000 : Int) * 1 * (7014180515360153576529 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P06AtanMagnitude) = N3.frac (637354964050000000000) (7014180515360153576529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P06AtanReduced = N3.frac (637354964050000000000) (7014180515360153576529) := rfl
  have hInt14 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 7014180515360153576529 = (637354964050000000000 : Int) * 7014180515360153576529 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P06AtanMagnitude) = q11EdgeS001G032082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P06AtanIndex_exact : atIdx q11EdgeS001G032082P06AtanReduced = q11EdgeS001G032082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P06AtanReduced = N3.frac (637354964050000000000) (7014180515360153576529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7014180515360153576529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7014180515360153576528 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 7014180515360153576529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915340802960153576528 rfl
  have hBridge13 : q11EdgeS001G032082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P06AtanIndex]
theorem q11EdgeS001G032082P06AtanRatio_exact : (q11EdgeS001G032082P06AtanReduced - (q11EdgeS001G032082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P06AtanReduced * ((q11EdgeS001G032082P06AtanIndex : Rat) / 4)) = q11EdgeS001G032082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P06AtanReduced = N3.frac (637354964050000000000) (7014180515360153576529) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 7014180515360153576529) * (7014180515360153576529 : Int) = (637354964050000000000 : Int) * 7014180515360153576529 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P06AtanReduced - ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (7014180515360153576529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7014180515360153576529 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P06AtanReduced * ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P06AtanReduced * ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (7014180515360153576529 : Int) = (637354964050000000000 : Int) * 7014180515360153576529 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P06AtanReduced - ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P06AtanReduced * ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (7014180515360153576529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P06AtanRatio = N3.frac (637354964050000000000) (7014180515360153576529) := rfl
  have hInt35 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7014180515360153576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 7014180515360153576529 = (637354964050000000000 : Int) * 7014180515360153576529 := rfl
  have hBridge38 : ((q11EdgeS001G032082P06AtanReduced - ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P06AtanReduced * ((q11EdgeS001G032082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P06AtanDown_exact : rdn q11EdgeS001G032082P06AtanRatio = q11EdgeS001G032082P06AtanDown := by
  have hBridge1 : q11EdgeS001G032082P06AtanRatio = N3.frac (637354964050000000000) (7014180515360153576529) := rfl
  have hInt2 : 0 < (7014180515360153576529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99908919147 : Int) * 7014180515360153576529 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2149086189861262099237 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((99908919147 : Int)+1) * 7014180515360153576529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4865094325498891477291 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P06AtanRatio) = N3.frac (99908919147) 1099511627776 := root129_rdn_cert (99908919147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99908919147 : Int) * 1099511627776 = (99908919147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P06AtanRatio) = q11EdgeS001G032082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P06AtanUp_exact : rup q11EdgeS001G032082P06AtanRatio = q11EdgeS001G032082P06AtanUp := by
  have hBridge1 : q11EdgeS001G032082P06AtanRatio = N3.frac (637354964050000000000) (7014180515360153576529) := rfl
  have hInt2 : 0 < (7014180515360153576529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99908919148 : Int)-1) * 7014180515360153576529 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2149086189861262099236 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (99908919148 : Int) * 7014180515360153576529 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4865094325498891477292 rfl
  have hBridge5 : (rup q11EdgeS001G032082P06AtanRatio) = N3.frac (99908919148) 1099511627776 := root129_rup_cert (99908919148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P06AtanUp = N3.frac (24977229787) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99908919148 : Int) * 274877906944 = (24977229787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P06AtanRatio) = q11EdgeS001G032082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P06AtanH0 : Rat := ((991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G032082P06AtanH1 : Rat := ((818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G032082P06AtanH2 : Rat := ((135249979575068278813030741191953867503016854774251390197935591120868369957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G032082P06AtanH3 : Rat := ((15973973468368291755965046164571601791263887342551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G032082P06AtanH4 : Rat := ((13208347886634824872899455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G032082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P06AtanP1 : Rat := ((9981792125121783207609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G032082P06AtanP2 : Rat := ((99636174029143244950352343707905536795496881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G032082P06AtanP3 : Rat := ((994547577301365575809530646215053487800668087069988710235134967529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G032082P06AtanP4 : Rat := ((9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G032082P06AtanP5 : Rat := ((99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G032082P06AtanP6 : Rat := ((989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G032082P06AtanH6_exact : hsum (-q11EdgeS001G032082P06AtanDown ^ 2) 6 0 = q11EdgeS001G032082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge8 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (-9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P06AtanH5_exact : hsum (-q11EdgeS001G032082P06AtanDown ^ 2) 5 1 = q11EdgeS001G032082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge8 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (-9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9981792125121783207609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH6)) = q11EdgeS001G032082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P06AtanDown ^ 2) 5 0 q11EdgeS001G032082P06AtanH6 q11EdgeS001G032082P06AtanH5 q11EdgeS001G032082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b62d684eaeaa1fe : q11EdgeS001G032082P06AtanH4 = N3.frac (13208347886634824872899455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanH4_exact : hsum (-q11EdgeS001G032082P06AtanDown ^ 2) 4 2 = q11EdgeS001G032082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge8 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (-9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P06AtanH4 = N3.frac (13208347886634824872899455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b62d684eaeaa1fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9981792125121783207609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9981792125121783207609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH5) = N3.frac (-9981792125121783207609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9981792125121783207609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13208347886634824872899455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH5)) = N3.frac (13208347886634824872899455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13208347886634824872899455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13208347886634824872899455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH5)) = q11EdgeS001G032082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P06AtanDown ^ 2) 4 1 q11EdgeS001G032082P06AtanH5 q11EdgeS001G032082P06AtanH4 q11EdgeS001G032082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1517153fce351fd6 : q11EdgeS001G032082P06AtanH3 = N3.frac (15973973468368291755965046164571601791263887342551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanH3_exact : hsum (-q11EdgeS001G032082P06AtanDown ^ 2) 3 3 = q11EdgeS001G032082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge8 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (-9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P06AtanH3 = N3.frac (15973973468368291755965046164571601791263887342551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1517153fce351fd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P06AtanH4 = N3.frac (13208347886634824872899455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b62d684eaeaa1fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9981792125121783207609 : Int) * (13208347886634824872899455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14649220324520049182212427901073060707338661455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH4) = N3.frac (-14649220324520049182212427901073060707338661455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14649220324520049182212427901073060707338661455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15973973468368291755965046164571601791263887342551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH4)) = N3.frac (15973973468368291755965046164571601791263887342551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15973973468368291755965046164571601791263887342551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15973973468368291755965046164571601791263887342551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH4)) = q11EdgeS001G032082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P06AtanDown ^ 2) 3 2 q11EdgeS001G032082P06AtanH4 q11EdgeS001G032082P06AtanH3 q11EdgeS001G032082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b8703558bf581831 : q11EdgeS001G032082P06AtanH2 = N3.frac (135249979575068278813030741191953867503016854774251390197935591120868369957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanH2_exact : hsum (-q11EdgeS001G032082P06AtanDown ^ 2) 2 4 = q11EdgeS001G032082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge8 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (-9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P06AtanH2 = N3.frac (135249979575068278813030741191953867503016854774251390197935591120868369957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8703558bf581831
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P06AtanH3 = N3.frac (15973973468368291755965046164571601791263887342551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1517153fce351fd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9981792125121783207609 : Int) * (15973973468368291755965046164571601791263887342551 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-159448882573462912976633273050171643139881057034253915485617275732670559 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH3) = N3.frac (-159448882573462912976633273050171643139881057034253915485617275732670559) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-159448882573462912976633273050171643139881057034253915485617275732670559 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135249979575068278813030741191953867503016854774251390197935591120868369957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH3)) = N3.frac (135249979575068278813030741191953867503016854774251390197935591120868369957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135249979575068278813030741191953867503016854774251390197935591120868369957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135249979575068278813030741191953867503016854774251390197935591120868369957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH3)) = q11EdgeS001G032082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P06AtanDown ^ 2) 2 3 q11EdgeS001G032082P06AtanH3 q11EdgeS001G032082P06AtanH2 q11EdgeS001G032082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2efd85658332e032 : q11EdgeS001G032082P06AtanH1 = N3.frac (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanH1_exact : hsum (-q11EdgeS001G032082P06AtanDown ^ 2) 1 5 = q11EdgeS001G032082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge8 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (-9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P06AtanH1 = N3.frac (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2efd85658332e032
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P06AtanH2 = N3.frac (135249979575068278813030741191953867503016854774251390197935591120868369957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8703558bf581831
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9981792125121783207609 : Int) * (135249979575068278813030741191953867503016854774251390197935591120868369957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1350037181045298568134918149611795846853985920694361559506854534587535876095052038335834749402813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH2) = N3.frac (-1350037181045298568134918149611795846853985920694361559506854534587535876095052038335834749402813) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1350037181045298568134918149611795846853985920694361559506854534587535876095052038335834749402813 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH2)) = N3.frac (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH2)) = q11EdgeS001G032082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P06AtanDown ^ 2) 1 4 q11EdgeS001G032082P06AtanH2 q11EdgeS001G032082P06AtanH1 q11EdgeS001G032082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d1d4e427d5bb32be : q11EdgeS001G032082P06AtanH0 = N3.frac (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanH0_exact : hsum (-q11EdgeS001G032082P06AtanDown ^ 2) 0 6 = q11EdgeS001G032082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge8 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (-9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P06AtanH0 = N3.frac (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1d4e427d5bb32be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P06AtanH1 = N3.frac (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2efd85658332e032
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9981792125121783207609 : Int) * (818304897286414486017678602426442176581479283345228231751090455407791986797261455643832899222373321 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2722716459894040593736959906855727463617468570029299649829558044572997577331357952598688505706377028698133263269681933163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH1) = N3.frac (-2722716459894040593736959906855727463617468570029299649829558044572997577331357952598688505706377028698133263269681933163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2722716459894040593736959906855727463617468570029299649829558044572997577331357952598688505706377028698133263269681933163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH1)) = N3.frac (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P06AtanDown ^ 2)) * q11EdgeS001G032082P06AtanH1)) = q11EdgeS001G032082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P06AtanDown ^ 2) 0 5 q11EdgeS001G032082P06AtanH1 q11EdgeS001G032082P06AtanH0 q11EdgeS001G032082P06AtanH1_exact hBridge33
theorem q11EdgeS001G032082P06AtanP0_exact : (q11EdgeS001G032082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7afd3cd8053013ee : q11EdgeS001G032082P06AtanP1 = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanP1_exact : (q11EdgeS001G032082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P06AtanP1 = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7afd3cd8053013ee
  have hBridge2 : q11EdgeS001G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge10 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9981792125121783207609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06AtanP0 * (q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9981792125121783207609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9981792125121783207609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P06AtanP0 * (q11EdgeS001G032082P06AtanDown ^ 2)) = q11EdgeS001G032082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06AtanDown ^ 2) 0 q11EdgeS001G032082P06AtanP0 q11EdgeS001G032082P06AtanP1 q11EdgeS001G032082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b6752685bd1015e : q11EdgeS001G032082P06AtanP2 = N3.frac (99636174029143244950352343707905536795496881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanP2_exact : (q11EdgeS001G032082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P06AtanP2 = N3.frac (99636174029143244950352343707905536795496881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b6752685bd1015e
  have hBridge2 : q11EdgeS001G032082P06AtanP1 = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7afd3cd8053013ee
  have hBridge3 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge10 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9981792125121783207609 : Int) * (9981792125121783207609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (99636174029143244950352343707905536795496881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06AtanP1 * (q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (99636174029143244950352343707905536795496881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99636174029143244950352343707905536795496881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (99636174029143244950352343707905536795496881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P06AtanP1 * (q11EdgeS001G032082P06AtanDown ^ 2)) = q11EdgeS001G032082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06AtanDown ^ 2) 1 q11EdgeS001G032082P06AtanP1 q11EdgeS001G032082P06AtanP2 q11EdgeS001G032082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6f2c61684707db3 : q11EdgeS001G032082P06AtanP3 = N3.frac (994547577301365575809530646215053487800668087069988710235134967529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanP3_exact : (q11EdgeS001G032082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P06AtanP3 = N3.frac (994547577301365575809530646215053487800668087069988710235134967529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6f2c61684707db3
  have hBridge2 : q11EdgeS001G032082P06AtanP2 = N3.frac (99636174029143244950352343707905536795496881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b6752685bd1015e
  have hBridge3 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge10 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99636174029143244950352343707905536795496881 : Int) * (9981792125121783207609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (994547577301365575809530646215053487800668087069988710235134967529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06AtanP2 * (q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (994547577301365575809530646215053487800668087069988710235134967529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994547577301365575809530646215053487800668087069988710235134967529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (994547577301365575809530646215053487800668087069988710235134967529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P06AtanP2 * (q11EdgeS001G032082P06AtanDown ^ 2)) = q11EdgeS001G032082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06AtanDown ^ 2) 2 q11EdgeS001G032082P06AtanP2 q11EdgeS001G032082P06AtanP3 q11EdgeS001G032082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d11309338b32f87d : q11EdgeS001G032082P06AtanP4 = N3.frac (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanP4_exact : (q11EdgeS001G032082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P06AtanP4 = N3.frac (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d11309338b32f87d
  have hBridge2 : q11EdgeS001G032082P06AtanP3 = N3.frac (994547577301365575809530646215053487800668087069988710235134967529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6f2c61684707db3
  have hBridge3 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge10 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (994547577301365575809530646215053487800668087069988710235134967529 : Int) * (9981792125121783207609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06AtanP3 * (q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P06AtanP3 * (q11EdgeS001G032082P06AtanDown ^ 2)) = q11EdgeS001G032082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06AtanDown ^ 2) 3 q11EdgeS001G032082P06AtanP3 q11EdgeS001G032082P06AtanP4 q11EdgeS001G032082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_519de7f6eeba3635 : q11EdgeS001G032082P06AtanP5 = N3.frac (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanP5_exact : (q11EdgeS001G032082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P06AtanP5 = N3.frac (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_519de7f6eeba3635
  have hBridge2 : q11EdgeS001G032082P06AtanP4 = N3.frac (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d11309338b32f87d
  have hBridge3 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge10 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9927367175165718850445183684213599859911348070219895942120522440804954494081719680728161 : Int) * (9981792125121783207609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06AtanP4 * (q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P06AtanP4 * (q11EdgeS001G032082P06AtanDown ^ 2)) = q11EdgeS001G032082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06AtanDown ^ 2) 4 q11EdgeS001G032082P06AtanP4 q11EdgeS001G032082P06AtanP5 q11EdgeS001G032082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb09d667d0c506f9 : q11EdgeS001G032082P06AtanP6 = N3.frac (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanP6_exact : (q11EdgeS001G032082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P06AtanP6 = N3.frac (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cb09d667d0c506f9
  have hBridge2 : q11EdgeS001G032082P06AtanP5 = N3.frac (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_519de7f6eeba3635
  have hBridge3 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99908919147 : Int) * (99908919147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9981792125121783207609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P06AtanDown ^ 2) = (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanDown) := pow_two q11EdgeS001G032082P06AtanDown
  have hBridge10 : (q11EdgeS001G032082P06AtanDown ^ 2) = N3.frac (9981792125121783207609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99092915492261654609041765851005288526252921693095741351748737798314313662116361801778423365221983827355777049 : Int) * (9981792125121783207609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P06AtanP5 * (q11EdgeS001G032082P06AtanDown ^ 2)) = N3.frac (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P06AtanP5 * (q11EdgeS001G032082P06AtanDown ^ 2)) = q11EdgeS001G032082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P06AtanDown ^ 2) 5 q11EdgeS001G032082P06AtanP5 q11EdgeS001G032082P06AtanP6 q11EdgeS001G032082P06AtanP5_exact hBridge19
def q11EdgeS001G032082P06AtanSeries : QI := ⟨((1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Rat) / (5005 * 2 ^ 520)), ((1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G032082P06AtanShifted : QI := ⟨((1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Rat) / (5005 * 2 ^ 520)), ((1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G032082P06AtanPositive : QI := ⟨((485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G032082P06AtanValue : QI := ⟨((406868381733 : Rat) / 274877906944), ((813736763467 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_847a47e33f23425c : q11EdgeS001G032082P06AtanSeries.lo = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5351045170bad26e : q11EdgeS001G032082P06AtanSeries.hi = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanSeries_exact : atser q11EdgeS001G032082P06AtanRatio = q11EdgeS001G032082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P06AtanRatio q11EdgeS001G032082P06AtanDown q11EdgeS001G032082P06AtanUp q11EdgeS001G032082P06AtanH0 q11EdgeS001G032082P06AtanP6 q11EdgeS001G032082P06AtanSeries
    q11EdgeS001G032082P06AtanDown_exact q11EdgeS001G032082P06AtanUp_exact q11EdgeS001G032082P06AtanH0_exact q11EdgeS001G032082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P06AtanDown = N3.frac (99908919147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P06AtanUp = N3.frac (24977229787) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G032082P06AtanH0 = N3.frac (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1d4e427d5bb32be
  have hBridge7 : q11EdgeS001G032082P06AtanP6 = N3.frac (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cb09d667d0c506f9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99908919147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99908919147 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (99908919147 : Int) * (991443486603565766423791921314303844153319261669221752789974294223576336899152501979814772507146688074124587946238103016597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (99054047141895429799531714403742568740105262785788012357907163433791677384439860013124071532452716938466542599925393417095846472082759 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanH0) = N3.frac (99054047141895429799531714403742568740105262785788012357907163433791677384439860013124071532452716938466542599925393417095846472082759) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99908919147 : Int) * (989124883516015735515978245683861297443889213128334343105315504384857437217788828697592539309510536082880780207781648134863884365841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (98822398013487409199245606874639800089084045163664206820092323633512245666113692716467606323424307357649161960619534543736519174957165837657627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanP6) = N3.frac (98822398013487409199245606874639800089084045163664206820092323633512245666113692716467606323424307357649161960619534543736519174957165837657627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (98822398013487409199245606874639800089084045163664206820092323633512245666113692716467606323424307357649161960619534543736519174957165837657627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (98822398013487409199245606874639800089084045163664206820092323633512245666113692716467606323424307357649161960619534543736519174957165837657627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanP6) / (13 : Rat)) = N3.frac (98822398013487409199245606874639800089084045163664206820092323633512245666113692716467606323424307357649161960619534543736519174957165837657627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((99054047141895429799531714403742568740105262785788012357907163433791677384439860013124071532452716938466542599925393417095846472082759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (98822398013487409199245606874639800089084045163664206820092323633512245666113692716467606323424307357649161960619534543736519174957165837657627 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanH0) - ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanP6) / (13 : Rat))) = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((99054047141895429799531714403742568740105262785788012357907163433791677384439860013124071532452716938466542599925393417095846472082759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (98822398013487409199245606874639800089084045163664206820092323633512245666113692716467606323424307357649161960619534543736519174957165837657627 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1556736936653144682698749595013755303273062896090684821861560700921316461073453273559151551164792294567146422653413024051296881551745608167807948635895043640987 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanH0) + ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanP6) / (13 : Rat))) = N3.frac (1556736936653144682698749595013755303273062896090684821861560700921316461073453273559151551164792294567146422653413024051296881551745608167807948635895043640987) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24977229787 : Int) * 1099511627776 - (99908919147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G032082P06AtanUp - q11EdgeS001G032082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1556736936653144682698749595013755303273062896090684821861560700921316461073453273559151551164792294567146422653413024051296881551745608167807948635895043640987 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanH0) + ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P06AtanUp - q11EdgeS001G032082P06AtanDown)) = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P06AtanSeries.lo = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_847a47e33f23425c
  have hBridge52 : q11EdgeS001G032082P06AtanSeries.hi = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5351045170bad26e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanH0) - ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanP6) / (13 : Rat))) = q11EdgeS001G032082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanH0) + ((q11EdgeS001G032082P06AtanDown * q11EdgeS001G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P06AtanUp - q11EdgeS001G032082P06AtanDown)) = q11EdgeS001G032082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff7a40e2ab505357 : q11EdgeS001G032082P06AtanShifted.lo = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a934a362ffb9f1bb : q11EdgeS001G032082P06AtanShifted.hi = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanShifted_exact : atanS q11EdgeS001G032082P06AtanReduced = q11EdgeS001G032082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P06AtanReduced q11EdgeS001G032082P06AtanRatio q11EdgeS001G032082P06AtanIndex q11EdgeS001G032082P06AtanSeries q11EdgeS001G032082P06AtanShifted
    q11EdgeS001G032082P06AtanIndex_exact q11EdgeS001G032082P06AtanRatio_exact q11EdgeS001G032082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P06AtanSeries.lo = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_847a47e33f23425c
  have hBridge5 : q11EdgeS001G032082P06AtanSeries.hi = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5351045170bad26e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P06AtanSeries.lo) = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P06AtanSeries.hi) = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P06AtanShifted.lo = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7a40e2ab505357
  have hBridge17 : q11EdgeS001G032082P06AtanShifted.hi = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a934a362ffb9f1bb
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P06AtanSeries.lo) = q11EdgeS001G032082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P06AtanSeries.hi) = q11EdgeS001G032082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dba97fedc33a053b : q11EdgeS001G032082P06AtanPositive.lo = N3.frac (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_606a302876920d7a : q11EdgeS001G032082P06AtanPositive.hi = N3.frac (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P06AtanPositive_exact : atanP q11EdgeS001G032082P06AtanMagnitude = q11EdgeS001G032082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P06AtanMagnitude q11EdgeS001G032082P06AtanReduced q11EdgeS001G032082P06AtanShifted q11EdgeS001G032082P06AtanPositive
    q11EdgeS001G032082P06AtanReduced_exact q11EdgeS001G032082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P06AtanMagnitude = N3.frac (7014180515360153576529) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (7014180515360153576529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6376825551310153576528 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P06AtanShifted.lo = N3.frac (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7a40e2ab505357
  have hBridge24 : q11EdgeS001G032082P06AtanShifted.hi = N3.frac (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a934a362ffb9f1bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1556736936668769034193081136131820197408177693450956555565598881531366541656378259111944478093494426612979199969067957841559521699337325286082786503853025971867 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P06AtanShifted.hi) = N3.frac (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1556736936653068589452279209708671884155769423444616227146784679482064989984255469129988643621400614510277385936747634196587204510146931048043231618200047268197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P06AtanShifted.lo) = N3.frac (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P06AtanPositive.lo = N3.frac (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dba97fedc33a053b
  have hBridge46 : q11EdgeS001G032082P06AtanPositive.hi = N3.frac (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_606a302876920d7a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P06AtanShifted.hi) = q11EdgeS001G032082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P06AtanShifted.lo) = q11EdgeS001G032082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P06AtanValue_exact : atanI q11EdgeS001G032082P06AtanArgument = q11EdgeS001G032082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P06AtanArgument q11EdgeS001G032082P06AtanMagnitude q11EdgeS001G032082P06AtanPositive q11EdgeS001G032082P06AtanValue
    q11EdgeS001G032082P06AtanMagnitude_exact q11EdgeS001G032082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P06AtanArgument = N3.frac (7014180515360153576529) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (7014180515360153576529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7014180515360153576529 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P06AtanPositive.lo = N3.frac (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dba97fedc33a053b
  have hBridge10 : q11EdgeS001G032082P06AtanPositive.hi = N3.frac (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_606a302876920d7a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1627473526932 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134820119447038187351530931791909207555214123134522049207514789762927889856324837262844706398402550746319051674058765155892380424081432086950830963997177848901416527748661248 rfl
  have hInt13 : (485004776621083193844044209149974184559840668957935395184722481782591847686251264929982748242086031077084273434222828425659538699266655157219033494584410355790849117555718673 : Int) * 1099511627776 < ((1627473526932 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192846280403365613836789356860533467581671745674388736219762676183495103163783085680970629843420455384484705407109997952130266956161695757687354647699359751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P06AtanPositive.lo) = N3.frac (1627473526932) 1099511627776 := root129_rdn_cert (1627473526932 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1627473526934 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136415912288621885519889789155951233499161714858768404509293220633003960672383103368097935820376582346599507522728184044981636022102180046501718891369128127319828135344603135 rfl
  have hInt17 : (485004776621382656063791708752206785102121234291394224321568986208448336116411234527131928531437627593786645823751041426226512142974622886295972958400088632031671576375920111 : Int) * 1099511627776 ≤ (1627473526934 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191250487561781915668430499496491441637724153950142380917984245313419032347724819575717400421446423784204249558440579063041011358140947798136466720327409472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G032082P06AtanPositive.hi) = N3.frac (1627473526934) 1099511627776 := root129_rup_cert (1627473526934 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P06AtanValue.lo = N3.frac (406868381733) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G032082P06AtanValue.hi = N3.frac (813736763467) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627473526932 : Int) * 274877906944 = (406868381733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P06AtanPositive.lo) = q11EdgeS001G032082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627473526934 : Int) * 549755813888 = (813736763467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P06AtanPositive.hi) = q11EdgeS001G032082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P06 : EV := ⟨⟨((-808795228217 : Rat) / 1099511627776), ((-808795228215 : Rat) / 1099511627776)⟩, ⟨((746598491437 : Rat) / 2199023255552), ((746598491439 : Rat) / 2199023255552)⟩, ⟨((406868381733 : Rat) / 274877906944), ((813736763467 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G032082P06AtU_exact : edge q11EdgeS001G032082P06U q11EdgeS001G032082Y = q11EdgeS001G032082P06 := by
  refine q11Edge082_exact q11EdgeS001G032082P06U q11EdgeS001G032082Y q11EdgeS001G032082P06LogArgument q11EdgeS001G032082P06AtanArgument q11EdgeS001G032082P06LogValue q11EdgeS001G032082P06AtanValue q11EdgeS001G032082P06
    q11EdgeS001G032082P06LogArgument_exact q11EdgeS001G032082P06AtanArgument_exact q11EdgeS001G032082P06LogValue_exact q11EdgeS001G032082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P06U = N3.frac (7014180515360153576529) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (7014180515360153576529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7014180515360153576529 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P06LogValue.lo = N3.frac (746598491437) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082P06LogValue.hi = N3.frac (746598491439) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746598491437 : Int) * (2199023255552 : Int) = (746598491437 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.lo) = N3.frac (746598491437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746598491439 : Int) * (2199023255552 : Int) = (746598491439 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.hi) = N3.frac (746598491439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P06AtanValue.lo = N3.frac (406868381733) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G032082P06AtanValue.hi = N3.frac (813736763467) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746598491437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452424764115 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452424764115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7014180515360153576529 : Int) * (-1452424764115 : Int) * (2205836933368896877127891156992000 : Int) = (-2037513896096400038532061285091367 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2037513896096400038532061285091367) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (406868381733 : Int) * (2154137630243063356570206208 : Int) = (405186848144559205779140625 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.lo) = N3.frac (405186848144559205779140625) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2037513896096400038532061285091367 : Int) * 2154137630243063356570206208 + (405186848144559205779140625 : Int) * 2205836933368896877127891156992000) * (2205836933368896877127891156992000 : Int) = (-1622602563596371411814221285091367 : Int) * 2205836933368896877127891156992000 * 2154137630243063356570206208 := rfl
  have hBridge57 : ((q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.lo)) = N3.frac (-1622602563596371411814221285091367) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746598491439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452424764113 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452424764113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7014180515360153576529 : Int) * (-1452424764113 : Int) * (11029184666844484385639455784960000 : Int) = (-10187569480467971831629586118303777 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10187569480467971831629586118303777) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (813736763467 : Int) * (4308275260486126713140412416 : Int) = (810373696290114278689609375 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.hi) = N3.frac (810373696290114278689609375) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10187569480467971831629586118303777 : Int) * 4308275260486126713140412416 + (810373696290114278689609375 : Int) * 11029184666844484385639455784960000) * (11029184666844484385639455784960000 : Int) = (-8113012817965279278184186118303777 : Int) * 11029184666844484385639455784960000 * 4308275260486126713140412416 := rfl
  have hBridge77 : ((q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.hi)) = N3.frac (-8113012817965279278184186118303777) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2205836933368896877127891156992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-808795228217 : Int) * 2205836933368896877127891156992000 ≤ (-1622602563596371411814221285091367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227480735265653338605324188254208 rfl
  have hInt80 : (-1622602563596371411814221285091367 : Int) * 1099511627776 < ((-808795228217 : Int)+1) * 2205836933368896877127891156992000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1978356198103243538522566968737791 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.lo))) = N3.frac (-808795228217) 1099511627776 := root129_rdn_cert (-808795228217 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11029184666844484385639455784960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-808795228215 : Int)-1) * 11029184666844484385639455784960000 < (-8113012817965279278184186118303777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8335681857375390212835863112450047 rfl
  have hInt84 : (-8113012817965279278184186118303777 : Int) * 1099511627776 ≤ (-808795228215 : Int) * 11029184666844484385639455784960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693502809469094172803592672509952 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.hi))) = N3.frac (-808795228215) 1099511627776 := root129_rup_cert (-808795228215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P06.g.lo = N3.frac (-808795228217) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-808795228217 : Int) * 1099511627776 = (-808795228217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.lo))) = q11EdgeS001G032082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P06.g.hi = N3.frac (-808795228215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-808795228215 : Int) * 1099511627776 = (-808795228215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P06AtanValue.hi))) = q11EdgeS001G032082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P06.l.lo = N3.frac (746598491437) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746598491437 : Int) * 2199023255552 = (746598491437 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.lo) = q11EdgeS001G032082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P06.l.hi = N3.frac (746598491439) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746598491439 : Int) * 2199023255552 = (746598491439 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P06LogValue.hi) = q11EdgeS001G032082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P06.a.lo = N3.frac (406868381733) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406868381733 : Int) * 274877906944 = (406868381733 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G032082P06AtanValue.lo = q11EdgeS001G032082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P06.a.hi = N3.frac (813736763467) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (813736763467 : Int) * 549755813888 = (813736763467 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G032082P06AtanValue.hi = q11EdgeS001G032082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P06_exact : edge (q11EdgeS001G032082X - pinnedEdge 6) q11EdgeS001G032082Y = q11EdgeS001G032082P06 := by
  rw [q11EdgeS001G032082P06U_exact]
  exact q11EdgeS001G032082P06AtU_exact

end Li2Lean.P0.Q11Data
end
