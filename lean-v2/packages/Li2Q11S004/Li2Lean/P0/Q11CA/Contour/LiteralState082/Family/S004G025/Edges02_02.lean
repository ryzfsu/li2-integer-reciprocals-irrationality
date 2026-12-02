/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082P02U : Rat := ((8914145934985128233909 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082P02LogArgument : Rat := ((104378088970947729075710004189256665417420281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082P02AtanArgument : Rat := ((8914145934985128233909 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082P02U_exact : q11EdgeS004G025082X - pinnedEdge 2 = q11EdgeS004G025082P02U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (16 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (8914145934985128233909 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 2) = N3.frac (8914145934985128233909) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P02U = N3.frac (8914145934985128233909) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8914145934985128233909 : Int) * 5950252330075164205000 = (8914145934985128233909 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 2) = q11EdgeS004G025082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P02LogArgument_exact : q11EdgeS004G025082P02U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P02LogArgument := by
  have hBridge1 : q11EdgeS004G025082P02U = N3.frac (8914145934985128233909) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8914145934985128233909 : Int) * (8914145934985128233909 : Int) * (35405502791564920871873344957713282025000000 : Int) = (79461997750211886038507504189256665417420281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082P02U * q11EdgeS004G025082P02U) = N3.frac (79461997750211886038507504189256665417420281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02U ^ 2) = (q11EdgeS004G025082P02U * q11EdgeS004G025082P02U) := pow_two q11EdgeS004G025082P02U
  have hBridge8 : (q11EdgeS004G025082P02U ^ 2) = N3.frac (79461997750211886038507504189256665417420281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((79461997750211886038507504189256665417420281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (104378088970947729075710004189256665417420281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P02U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (104378088970947729075710004189256665417420281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P02LogArgument = N3.frac (104378088970947729075710004189256665417420281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104378088970947729075710004189256665417420281 : Int) * 35405502791564920871873344957713282025000000 = (104378088970947729075710004189256665417420281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082P02U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P02AtanArgument_exact : q11EdgeS004G025082P02U / q11EdgeS004G025082Y = q11EdgeS004G025082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P02U = N3.frac (8914145934985128233909) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8914145934985128233909 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (8914145934985128233909 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P02U / q11EdgeS004G025082Y) = N3.frac (8914145934985128233909) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P02AtanArgument = N3.frac (8914145934985128233909) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8914145934985128233909 : Int) * 4991602069550000000000 = (8914145934985128233909 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P02U / q11EdgeS004G025082Y) = q11EdgeS004G025082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P02LogK : Int := 2
def q11EdgeS004G025082P02LogDown : Rat := ((405180386733 : Rat) / 549755813888)
def q11EdgeS004G025082P02LogUp : Rat := ((810360773467 : Rat) / 1099511627776)
def q11EdgeS004G025082P02LogY : Rat := ((-144575427155 : Rat) / 954936200621)
theorem q11EdgeS004G025082P02LogK_exact : logRed q11EdgeS004G025082P02LogArgument = q11EdgeS004G025082P02LogK := by
  have hBridge1 : q11EdgeS004G025082P02LogArgument = N3.frac (104378088970947729075710004189256665417420281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10837310666627248335076052438844167314333879 : Int) * 104378088970947729075710004189256665417420281 + (31949208111133331213827952739517485483642804 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P02LogArgument.num = (104378088970947729075710004189256665417420281 : Int) ∧ q11EdgeS004G025082P02LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (-10837310666627248335076052438844167314333879) (31949208111133331213827952739517485483642804) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 104378088970947729075710004189256665417420281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (104378088970947729075710004189256665417420281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 104378088970947729075710004189256665417420281 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104378088970947729075710004189256665417420281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (104378088970947729075710004189256665417420281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P02LogArgument / pow2z (2 : Int)) = N3.frac (104378088970947729075710004189256665417420281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (141622011166259683487493379830853128100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141622011166259683487493379830853128099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (104378088970947729075710004189256665417420281 : Int) * 3 ≤ (4 : Int) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253353777752195546722843506755642516147739157 rfl
  have hBridge42 : (q11EdgeS004G025082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (141622011166259683487493379830853128100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141622011166259683487493379830853128099999999 rfl
  have hInt45 : (2 : Int) * 141622011166259683487493379830853128100000000 ≤ (104378088970947729075710004189256665417420281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29890244580323820252143252906063740052260843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 104378088970947729075710004189256665417420281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G025082P02LogDown_exact : rdn (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK) = q11EdgeS004G025082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogArgument = N3.frac (104378088970947729075710004189256665417420281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104378088970947729075710004189256665417420281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (104378088970947729075710004189256665417420281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK) = N3.frac (104378088970947729075710004189256665417420281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141622011166259683487493379830853128100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (810360773466 : Int) * 141622011166259683487493379830853128100000000 ≤ (104378088970947729075710004189256665417420281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94204536307067031772710226804000674425325056 rfl
  have hInt18 : (104378088970947729075710004189256665417420281 : Int) * 1099511627776 < ((810360773466 : Int)+1) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47417474859192651714783153026852453674674943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK)) = N3.frac (810360773466) 1099511627776 := root129_rdn_cert (810360773466 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P02LogDown = N3.frac (405180386733) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810360773466 : Int) * 549755813888 = (405180386733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK)) = q11EdgeS004G025082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P02LogUp_exact : rup (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK) = q11EdgeS004G025082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogArgument = N3.frac (104378088970947729075710004189256665417420281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104378088970947729075710004189256665417420281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (104378088970947729075710004189256665417420281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK) = N3.frac (104378088970947729075710004189256665417420281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141622011166259683487493379830853128100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((810360773467 : Int)-1) * 141622011166259683487493379830853128100000000 < (104378088970947729075710004189256665417420281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94204536307067031772710226804000674425325055 rfl
  have hInt18 : (104378088970947729075710004189256665417420281 : Int) * 1099511627776 ≤ (810360773467 : Int) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47417474859192651714783153026852453674674944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK)) = N3.frac (810360773467) 1099511627776 := root129_rup_cert (810360773467 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P02LogUp = N3.frac (810360773467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810360773467 : Int) * 1099511627776 = (810360773467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P02LogArgument / pow2z q11EdgeS004G025082P02LogK)) = q11EdgeS004G025082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P02LogY_exact : logCoordinate q11EdgeS004G025082P02LogDown = q11EdgeS004G025082P02LogY := by
  have hBridge1 : q11EdgeS004G025082P02LogDown = N3.frac (405180386733) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((405180386733 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-144575427155 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P02LogDown - (1 : Rat)) = N3.frac (-144575427155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((405180386733 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (954936200621 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P02LogDown + (1 : Rat)) = N3.frac (954936200621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-144575427155 : Int) * 549755813888 * (954936200621 : Int) = (-144575427155 : Int) * 549755813888 * (954936200621 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P02LogDown - (1 : Rat)) / (q11EdgeS004G025082P02LogDown + (1 : Rat))) = N3.frac (-144575427155) (954936200621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P02LogDown = ((q11EdgeS004G025082P02LogDown - (1 : Rat)) / (q11EdgeS004G025082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P02LogDown = N3.frac (-144575427155) (954936200621) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt23 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-144575427155 : Int) * 954936200621 = (-144575427155 : Int) * 954936200621 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P02LogDown = q11EdgeS004G025082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P02LogH0 : Rat := ((440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068 : Rat) / 436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293)
def q11EdgeS004G025082P02LogH1 : Rat := ((161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231 : Rat) / 479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573)
def q11EdgeS004G025082P02LogH2 : Rat := ((534268145061623655898840537358519904554768551947970059151841713465349266528 : Rat) / 2627540281670782667135353487570187953547692973112497987922777080422444483265)
def q11EdgeS004G025082P02LogH3 : Rat := ((83820362056560768869775870890519003488495501463519 : Rat) / 576276173533545821591823200391356706106765384150533)
def q11EdgeS004G025082P02LogH4 : Rat := ((10219053107054634771188276 : Rat) / 90278411578390605317778459)
def q11EdgeS004G025082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P02LogP1 : Rat := ((20902054137050711394025 : Rat) / 911903147256470760785641)
def q11EdgeS004G025082P02LogP2 : Rat := ((436895867148198759375549148308333958805700625 : Rat) / 831567349976256596813597691762419489331551780881)
def q11EdgeS004G025082P02LogP3 : Rat := ((9132021067385365868970810972400748011042899413541019627810563765625 : Rat) / 758308883599071476806739823252579495973360165400432319746833212243129721)
def q11EdgeS004G025082P02LogP4 : Rat := ((190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625 : Rat) / 691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161)
def q11EdgeS004G025082P02LogP5 : Rat := ((3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625 : Rat) / 630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201)
def q11EdgeS004G025082P02LogP6 : Rat := ((83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625 : Rat) / 575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841)
theorem q11EdgeS004G025082P02LogH6_exact : hsum (q11EdgeS004G025082P02LogY ^ 2) 6 0 = q11EdgeS004G025082P02LogH6 := by
  have hBridge1 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt2 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge6 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge8 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P02LogH5_exact : hsum (q11EdgeS004G025082P02LogY ^ 2) 5 1 = q11EdgeS004G025082P02LogH5 := by
  have hBridge1 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt2 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge6 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge8 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20902054137050711394025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 911903147256470760785641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH6)) = q11EdgeS004G025082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 5 0 q11EdgeS004G025082P02LogH6 q11EdgeS004G025082P02LogH5 q11EdgeS004G025082P02LogH6_exact hBridge32
theorem q11EdgeS004G025082P02LogH4_exact : hsum (q11EdgeS004G025082P02LogY ^ 2) 4 2 = q11EdgeS004G025082P02LogH4 := by
  have hBridge1 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt2 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge6 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge8 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogH4 = N3.frac (10219053107054634771188276) (90278411578390605317778459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10030934619821178368642051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20902054137050711394025 : Int) * (1 : Int) * (10030934619821178368642051 : Int) = (20902054137050711394025 : Int) * 911903147256470760785641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH5) = N3.frac (20902054137050711394025) (10030934619821178368642051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10030934619821178368642051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90278411578390605317778459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10030934619821178368642051 + (20902054137050711394025 : Int) * 9) * (90278411578390605317778459 : Int) = (10219053107054634771188276 : Int) * 9 * 10030934619821178368642051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH5)) = N3.frac (10219053107054634771188276) (90278411578390605317778459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90278411578390605317778459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90278411578390605317778459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10219053107054634771188276 : Int) * 90278411578390605317778459 = (10219053107054634771188276 : Int) * 90278411578390605317778459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH5)) = q11EdgeS004G025082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 4 1 q11EdgeS004G025082P02LogH5 q11EdgeS004G025082P02LogH4 q11EdgeS004G025082P02LogH5_exact hBridge32
theorem q11EdgeS004G025082P02LogH3_exact : hsum (q11EdgeS004G025082P02LogY ^ 2) 3 3 = q11EdgeS004G025082P02LogH3 := by
  have hBridge1 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt2 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge6 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge8 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogH3 = N3.frac (83820362056560768869775870890519003488495501463519) (576276173533545821591823200391356706106765384150533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P02LogH4 = N3.frac (10219053107054634771188276) (90278411578390605317778459) := rfl
  have hInt19 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90278411578390605317778459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82325167647649403084546171484479529443823626307219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20902054137050711394025 : Int) * (10219053107054634771188276 : Int) * (82325167647649403084546171484479529443823626307219 : Int) = (213599201273052255032814200862782006381696450900 : Int) * 911903147256470760785641 * 90278411578390605317778459 := rfl
  have hBridge23 : ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH4) = N3.frac (213599201273052255032814200862782006381696450900) (82325167647649403084546171484479529443823626307219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82325167647649403084546171484479529443823626307219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (576276173533545821591823200391356706106765384150533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82325167647649403084546171484479529443823626307219 + (213599201273052255032814200862782006381696450900 : Int) * 7) * (576276173533545821591823200391356706106765384150533 : Int) = (83820362056560768869775870890519003488495501463519 : Int) * 7 * 82325167647649403084546171484479529443823626307219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH4)) = N3.frac (83820362056560768869775870890519003488495501463519) (576276173533545821591823200391356706106765384150533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (576276173533545821591823200391356706106765384150533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (576276173533545821591823200391356706106765384150533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83820362056560768869775870890519003488495501463519 : Int) * 576276173533545821591823200391356706106765384150533 = (83820362056560768869775870890519003488495501463519 : Int) * 576276173533545821591823200391356706106765384150533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH4)) = q11EdgeS004G025082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 3 2 q11EdgeS004G025082P02LogH4 q11EdgeS004G025082P02LogH3 q11EdgeS004G025082P02LogH4_exact hBridge32
theorem q11EdgeS004G025082P02LogH2_exact : hsum (q11EdgeS004G025082P02LogY ^ 2) 2 4 = q11EdgeS004G025082P02LogH2 := by
  have hBridge1 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt2 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge6 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge8 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogH2 = N3.frac (534268145061623655898840537358519904554768551947970059151841713465349266528) (2627540281670782667135353487570187953547692973112497987922777080422444483265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P02LogH3 = N3.frac (83820362056560768869775870890519003488495501463519) (576276173533545821591823200391356706106765384150533) := rfl
  have hInt19 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (576276173533545821591823200391356706106765384150533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (525508056334156533427070697514037590709538594622499597584555416084488896653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20902054137050711394025 : Int) * (83820362056560768869775870890519003488495501463519 : Int) * (525508056334156533427070697514037590709538594622499597584555416084488896653 : Int) = (1752017745493424494353967968896462769045991465094092313457259476172073975 : Int) * 911903147256470760785641 * 576276173533545821591823200391356706106765384150533 := rfl
  have hBridge23 : ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH3) = N3.frac (1752017745493424494353967968896462769045991465094092313457259476172073975) (525508056334156533427070697514037590709538594622499597584555416084488896653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (525508056334156533427070697514037590709538594622499597584555416084488896653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2627540281670782667135353487570187953547692973112497987922777080422444483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 525508056334156533427070697514037590709538594622499597584555416084488896653 + (1752017745493424494353967968896462769045991465094092313457259476172073975 : Int) * 5) * (2627540281670782667135353487570187953547692973112497987922777080422444483265 : Int) = (534268145061623655898840537358519904554768551947970059151841713465349266528 : Int) * 5 * 525508056334156533427070697514037590709538594622499597584555416084488896653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH3)) = N3.frac (534268145061623655898840537358519904554768551947970059151841713465349266528) (2627540281670782667135353487570187953547692973112497987922777080422444483265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2627540281670782667135353487570187953547692973112497987922777080422444483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2627540281670782667135353487570187953547692973112497987922777080422444483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (534268145061623655898840537358519904554768551947970059151841713465349266528 : Int) * 2627540281670782667135353487570187953547692973112497987922777080422444483265 = (534268145061623655898840537358519904554768551947970059151841713465349266528 : Int) * 2627540281670782667135353487570187953547692973112497987922777080422444483265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH3)) = q11EdgeS004G025082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 2 3 q11EdgeS004G025082P02LogH3 q11EdgeS004G025082P02LogH2 q11EdgeS004G025082P02LogH3_exact hBridge32
theorem q11EdgeS004G025082P02LogH1_exact : hsum (q11EdgeS004G025082P02LogY ^ 2) 1 5 = q11EdgeS004G025082P02LogH1 := by
  have hBridge1 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt2 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge6 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge8 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogH1 = N3.frac (161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231) (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P02LogH2 = N3.frac (534268145061623655898840537358519904554768551947970059151841713465349266528) (2627540281670782667135353487570187953547692973112497987922777080422444483265) := rfl
  have hInt19 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2627540281670782667135353487570187953547692973112497987922777080422444483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20902054137050711394025 : Int) * (534268145061623655898840537358519904554768551947970059151841713465349266528 : Int) * (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) = (2233460338355944067827330032503700228245295157978449848775479997815224769003494100235029230339040 : Int) * 911903147256470760785641 * 2627540281670782667135353487570187953547692973112497987922777080422444483265 := rfl
  have hBridge23 : ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH2) = N3.frac (2233460338355944067827330032503700228245295157978449848775479997815224769003494100235029230339040) (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 + (2233460338355944067827330032503700228245295157978449848775479997815224769003494100235029230339040 : Int) * 3) * (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) = (161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231 : Int) * 3 * 479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH2)) = N3.frac (161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231) (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231 : Int) * 479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 = (161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231 : Int) * 479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH2)) = q11EdgeS004G025082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 1 4 q11EdgeS004G025082P02LogH2 q11EdgeS004G025082P02LogH1 q11EdgeS004G025082P02LogH2_exact hBridge32
theorem q11EdgeS004G025082P02LogH0_exact : hsum (q11EdgeS004G025082P02LogY ^ 2) 0 6 = q11EdgeS004G025082P02LogH0 := by
  have hBridge1 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt2 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge6 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge8 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P02LogH0 = N3.frac (440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068) (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P02LogH1 = N3.frac (161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231) (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573) := rfl
  have hInt19 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20902054137050711394025 : Int) * (161970943831605303211081023041825451924131558083873439668237706142268605074223914158631798408792231 : Int) * (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) = (3385525436597414031687561161692996738928362758327080952449836333167643874850443902943068739472221822631012277850599819775 : Int) * 911903147256470760785641 * 479212450479748077429761079027965255087658788777684969458386678433360140915661260175190307535359573 := rfl
  have hBridge23 : ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH1) = N3.frac (3385525436597414031687561161692996738928362758327080952449836333167643874850443902943068739472221822631012277850599819775) (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 + (3385525436597414031687561161692996738928362758327080952449836333167643874850443902943068739472221822631012277850599819775 : Int) * 1) * (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) = (440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068 : Int) * 1 * 436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH1)) = N3.frac (440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068) (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068 : Int) * 436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 = (440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068 : Int) * 436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P02LogY ^ 2) * q11EdgeS004G025082P02LogH1)) = q11EdgeS004G025082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 0 5 q11EdgeS004G025082P02LogH1 q11EdgeS004G025082P02LogH0 q11EdgeS004G025082P02LogH1_exact hBridge32
theorem q11EdgeS004G025082P02LogP0_exact : (q11EdgeS004G025082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P02LogP0 := by
  have hBridge1 : q11EdgeS004G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P02LogP1_exact : (q11EdgeS004G025082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P02LogP1 := by
  have hBridge1 : q11EdgeS004G025082P02LogP1 = N3.frac (20902054137050711394025) (911903147256470760785641) := rfl
  have hBridge2 : q11EdgeS004G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt4 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge8 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge10 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20902054137050711394025 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 1 * 911903147256470760785641 := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogP0 * (q11EdgeS004G025082P02LogY ^ 2)) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20902054137050711394025 : Int) * 911903147256470760785641 = (20902054137050711394025 : Int) * 911903147256470760785641 := rfl
  have hBridge19 : (q11EdgeS004G025082P02LogP0 * (q11EdgeS004G025082P02LogY ^ 2)) = q11EdgeS004G025082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 0 q11EdgeS004G025082P02LogP0 q11EdgeS004G025082P02LogP1 q11EdgeS004G025082P02LogP0_exact hBridge19
theorem q11EdgeS004G025082P02LogP2_exact : (q11EdgeS004G025082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P02LogP2 := by
  have hBridge1 : q11EdgeS004G025082P02LogP2 = N3.frac (436895867148198759375549148308333958805700625) (831567349976256596813597691762419489331551780881) := rfl
  have hBridge2 : q11EdgeS004G025082P02LogP1 = N3.frac (20902054137050711394025) (911903147256470760785641) := rfl
  have hBridge3 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt4 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge8 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge10 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge9.trans hBridge8
  have hInt11 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (831567349976256596813597691762419489331551780881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20902054137050711394025 : Int) * (20902054137050711394025 : Int) * (831567349976256596813597691762419489331551780881 : Int) = (436895867148198759375549148308333958805700625 : Int) * 911903147256470760785641 * 911903147256470760785641 := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogP1 * (q11EdgeS004G025082P02LogY ^ 2)) = N3.frac (436895867148198759375549148308333958805700625) (831567349976256596813597691762419489331551780881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (831567349976256596813597691762419489331551780881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (831567349976256596813597691762419489331551780881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436895867148198759375549148308333958805700625 : Int) * 831567349976256596813597691762419489331551780881 = (436895867148198759375549148308333958805700625 : Int) * 831567349976256596813597691762419489331551780881 := rfl
  have hBridge19 : (q11EdgeS004G025082P02LogP1 * (q11EdgeS004G025082P02LogY ^ 2)) = q11EdgeS004G025082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 1 q11EdgeS004G025082P02LogP1 q11EdgeS004G025082P02LogP2 q11EdgeS004G025082P02LogP1_exact hBridge19
theorem q11EdgeS004G025082P02LogP3_exact : (q11EdgeS004G025082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P02LogP3 := by
  have hBridge1 : q11EdgeS004G025082P02LogP3 = N3.frac (9132021067385365868970810972400748011042899413541019627810563765625) (758308883599071476806739823252579495973360165400432319746833212243129721) := rfl
  have hBridge2 : q11EdgeS004G025082P02LogP2 = N3.frac (436895867148198759375549148308333958805700625) (831567349976256596813597691762419489331551780881) := rfl
  have hBridge3 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt4 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge8 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge10 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge9.trans hBridge8
  have hInt11 : (831567349976256596813597691762419489331551780881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (758308883599071476806739823252579495973360165400432319746833212243129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436895867148198759375549148308333958805700625 : Int) * (20902054137050711394025 : Int) * (758308883599071476806739823252579495973360165400432319746833212243129721 : Int) = (9132021067385365868970810972400748011042899413541019627810563765625 : Int) * 831567349976256596813597691762419489331551780881 * 911903147256470760785641 := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogP2 * (q11EdgeS004G025082P02LogY ^ 2)) = N3.frac (9132021067385365868970810972400748011042899413541019627810563765625) (758308883599071476806739823252579495973360165400432319746833212243129721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (758308883599071476806739823252579495973360165400432319746833212243129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (758308883599071476806739823252579495973360165400432319746833212243129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9132021067385365868970810972400748011042899413541019627810563765625 : Int) * 758308883599071476806739823252579495973360165400432319746833212243129721 = (9132021067385365868970810972400748011042899413541019627810563765625 : Int) * 758308883599071476806739823252579495973360165400432319746833212243129721 := rfl
  have hBridge19 : (q11EdgeS004G025082P02LogP2 * (q11EdgeS004G025082P02LogY ^ 2)) = q11EdgeS004G025082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 2 q11EdgeS004G025082P02LogP2 q11EdgeS004G025082P02LogP3 q11EdgeS004G025082P02LogP2_exact hBridge19
theorem q11EdgeS004G025082P02LogP4_exact : (q11EdgeS004G025082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P02LogP4 := by
  have hBridge1 : q11EdgeS004G025082P02LogP4 = N3.frac (190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625) (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161) := rfl
  have hBridge2 : q11EdgeS004G025082P02LogP3 = N3.frac (9132021067385365868970810972400748011042899413541019627810563765625) (758308883599071476806739823252579495973360165400432319746833212243129721) := rfl
  have hBridge3 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt4 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge8 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge10 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge9.trans hBridge8
  have hInt11 : (758308883599071476806739823252579495973360165400432319746833212243129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9132021067385365868970810972400748011042899413541019627810563765625 : Int) * (20902054137050711394025 : Int) * (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 : Int) = (190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625 : Int) * 758308883599071476806739823252579495973360165400432319746833212243129721 * 911903147256470760785641 := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogP3 * (q11EdgeS004G025082P02LogY ^ 2)) = N3.frac (190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625) (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625 : Int) * 691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 = (190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625 : Int) * 691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 := rfl
  have hBridge19 : (q11EdgeS004G025082P02LogP3 * (q11EdgeS004G025082P02LogY ^ 2)) = q11EdgeS004G025082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 3 q11EdgeS004G025082P02LogP3 q11EdgeS004G025082P02LogP4 q11EdgeS004G025082P02LogP3_exact hBridge19
theorem q11EdgeS004G025082P02LogP5_exact : (q11EdgeS004G025082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P02LogP5 := by
  have hBridge1 : q11EdgeS004G025082P02LogP5 = N3.frac (3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625) (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201) := rfl
  have hBridge2 : q11EdgeS004G025082P02LogP4 = N3.frac (190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625) (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161) := rfl
  have hBridge3 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt4 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge8 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge10 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge9.trans hBridge8
  have hInt11 : (691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190877998731176539953372719783014213102558965103872674654014514676430489987800997125390625 : Int) * (20902054137050711394025 : Int) * (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 : Int) = (3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625 : Int) * 691504257546534022265167502204856067947559579765779176707628684608023291364590563023362637136161 * 911903147256470760785641 := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogP4 * (q11EdgeS004G025082P02LogY ^ 2)) = N3.frac (3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625) (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625 : Int) * 630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 = (3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625 : Int) * 630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 := rfl
  have hBridge19 : (q11EdgeS004G025082P02LogP4 * (q11EdgeS004G025082P02LogY ^ 2)) = q11EdgeS004G025082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 4 q11EdgeS004G025082P02LogP4 q11EdgeS004G025082P02LogP5 q11EdgeS004G025082P02LogP4_exact hBridge19
theorem q11EdgeS004G025082P02LogP6_exact : (q11EdgeS004G025082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P02LogP6 := by
  have hBridge1 : q11EdgeS004G025082P02LogP6 = N3.frac (83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625) (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841) := rfl
  have hBridge2 : q11EdgeS004G025082P02LogP5 = N3.frac (3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625) (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201) := rfl
  have hBridge3 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hInt4 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge8 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge10 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge9.trans hBridge8
  have hInt11 : (630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3989742263050949037214100188212905614430744568098659659388377842408341500244278523455791414830779201316416015625 : Int) * (20902054137050711394025 : Int) * (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 : Int) = (83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625 : Int) * 630584908797933496865643726202058653647634984795259125792954359650673245551646201825616228765082291224820080754650664201 * 911903147256470760785641 := rfl
  have hBridge15 : (q11EdgeS004G025082P02LogP5 * (q11EdgeS004G025082P02LogY ^ 2)) = N3.frac (83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625) (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625 : Int) * 575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 = (83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625 : Int) * 575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 := rfl
  have hBridge19 : (q11EdgeS004G025082P02LogP5 * (q11EdgeS004G025082P02LogY ^ 2)) = q11EdgeS004G025082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02LogY ^ 2) 5 q11EdgeS004G025082P02LogP5 q11EdgeS004G025082P02LogP6 q11EdgeS004G025082P02LogP5_exact hBridge19
def q11EdgeS004G025082P02LogPositive : QI := ⟨((594369885479 : Rat) / 549755813888), ((1188739771059 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082P02LogPositive_exact : logPos q11EdgeS004G025082P02LogArgument q11EdgeS004G025082P02LogK = q11EdgeS004G025082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P02LogArgument q11EdgeS004G025082P02LogK q11EdgeS004G025082P02LogDown q11EdgeS004G025082P02LogUp q11EdgeS004G025082P02LogY q11EdgeS004G025082P02LogH0 q11EdgeS004G025082P02LogP6 q11EdgeS004G025082P02LogPositive
    q11EdgeS004G025082P02LogDown_exact q11EdgeS004G025082P02LogUp_exact q11EdgeS004G025082P02LogY_exact q11EdgeS004G025082P02LogH0_exact q11EdgeS004G025082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P02LogDown = N3.frac (405180386733) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P02LogUp = N3.frac (810360773467) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P02LogY = N3.frac (-144575427155) (954936200621) := rfl
  have hBridge7 : q11EdgeS004G025082P02LogH0 = N3.frac (440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068) (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293) := rfl
  have hBridge8 : q11EdgeS004G025082P02LogP6 = N3.frac (83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625) (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (405180386733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405180386732 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (954936200621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954936200620 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-144575427155 : Int) * 1 < (0 : Int) * 954936200621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144575427154 rfl
  have hBridge16 : q11EdgeS004G025082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082P02LogY) = N3.frac (144575427155) (954936200621) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-144575427155) (954936200621))
  have hInt18 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-144575427155 : Int) * (440380867233565327359578663419719643716739407221441655126967207571084203042141261768095115273674249641431328240823510111068 : Int) * (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 : Int) = (-63668251991182050356608493544729940540692011622861418964891479794267048681290323385973021841360419368234039866016073683274117593251540 : Int) * 954936200621 * 436995341796967913327891102258026646977811044463114574174517371237916559167290817865152046534202027818800315962972910291293 := rfl
  have hBridge22 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0) = N3.frac (-63668251991182050356608493544729940540692011622861418964891479794267048681290323385973021841360419368234039866016073683274117593251540) (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63668251991182050356608493544729940540692011622861418964891479794267048681290323385973021841360419368234039866016073683274117593251540 : Int) * (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 : Int) = (-127336503982364100713216987089459881081384023245722837929782959588534097362580646771946043682720838736468079732032147366548235186503080 : Int) * 1 * 417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) = N3.frac (-127336503982364100713216987089459881081384023245722837929782959588534097362580646771946043682720838736468079732032147366548235186503080) (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549119219905072167303843733668579440811030144627608064493118422441310627025890919537892135607736096110980665990628208154347860779043939571845892650771199261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144575427155 : Int) * (83393808775170156957036921669044401057832962716820399571540833545692024817761657182545023720927583402915045098183319461894179931640625 : Int) * (549119219905072167303843733668579440811030144627608064493118422441310627025890919537892135607736096110980665990628208154347860779043939571845892650771199261 : Int) = (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875 : Int) * 954936200621 * 575032362945270134187845198807970178899156470904791226954474100471405535399273880343988484166920520390077392425159028905097642993299765233537841 := rfl
  have hBridge32 : ((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) = N3.frac (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875) (549119219905072167303843733668579440811030144627608064493118422441310627025890919537892135607736096110980665990628208154347860779043939571845892650771199261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (954936200621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-144575427155 : Int) * (-144575427155 : Int) * (911903147256470760785641 : Int) = (20902054137050711394025 : Int) * 954936200621 * 954936200621 := rfl
  have hBridge37 : (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) = N3.frac (20902054137050711394025) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082P02LogY ^ 2) = (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogY) := pow_two q11EdgeS004G025082P02LogY
  have hBridge39 : (q11EdgeS004G025082P02LogY ^ 2) = N3.frac (20902054137050711394025) (911903147256470760785641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 911903147256470760785641 - (20902054137050711394025 : Int) * 1) * (911903147256470760785641 : Int) = (891001093119420049391616 : Int) * 1 * 911903147256470760785641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2)) = N3.frac (891001093119420049391616) (911903147256470760785641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (549119219905072167303843733668579440811030144627608064493118422441310627025890919537892135607736096110980665990628208154347860779043939571845892650771199261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (911903147256470760785641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (536532664307931773233754177362494311226880613399467841543830109623051035444690469633630650126862952668823965766161362971431656847970658916144262407558004736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (891001093119420049391616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875 : Int) * 911903147256470760785641 * (536532664307931773233754177362494311226880613399467841543830109623051035444690469633630650126862952668823965766161362971431656847970658916144262407558004736 : Int) = (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875 : Int) * 549119219905072167303843733668579440811030144627608064493118422441310627025890919537892135607736096110980665990628208154347860779043939571845892650771199261 * (891001093119420049391616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))) = N3.frac (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875) (536532664307931773233754177362494311226880613399467841543830109623051035444690469633630650126862952668823965766161362971431656847970658916144262407558004736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (536532664307931773233754177362494311226880613399467841543830109623051035444690469633630650126862952668823965766161362971431656847970658916144262407558004736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875 : Int) * (268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 : Int) = (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875 : Int) * 1 * 536532664307931773233754177362494311226880613399467841543830109623051035444690469633630650126862952668823965766161362971431656847970658916144262407558004736 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2)))) = N3.frac (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875) (268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G025082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G025082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((810360773467 : Int) * 549755813888 - (405180386733 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G025082P02LogUp - q11EdgeS004G025082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (810360773466 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (405180386733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (810360773466 : Int) = (1 : Int) * 1099511627776 * (405180386733 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082P02LogUp - q11EdgeS004G025082P02LogDown) / q11EdgeS004G025082P02LogDown) = N3.frac (1) (810360773466) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127336503982364100713216987089459881081384023245722837929782959588534097362580646771946043682720838736468079732032147366548235186503080 : Int) * 268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 - (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875 : Int) * 417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953) * (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) = (-18909494043167063008843527461678175504938339539746889257078681543268572061339393851909592410630632104653010485864299582398382445373712238184913549545764066005 : Int) * 417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 * 268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) = N3.frac (-18909494043167063008843527461678175504938339539746889257078681543268572061339393851909592410630632104653010485864299582398382445373712238184913549545764066005) (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18909494043167063008843527461678175504938339539746889257078681543268572061339393851909592410630632104653010485864299582398382445373712238184913549545764066005 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008) * (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 : Int) = (31947377145456672937862406571451704683423194839538956314265909937732402737122859276817946421245697297095169284120829094548434325111700663945953361560522541351936100527977511 : Int) * 61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) + ((q11EdgeS004G025082P02LogK : Rat) * L2.lo)) = N3.frac (31947377145456672937862406571451704683423194839538956314265909937732402737122859276817946421245697297095169284120829094548434325111700663945953361560522541351936100527977511) (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127336503982364100713216987089459881081384023245722837929782959588534097362580646771946043682720838736468079732032147366548235186503080 : Int) * 268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 + (12056695525752612799872007933408369823597334443423498571473294991393177698104752618147120614472712883298331117245942325699175809025372059326171875 : Int) * 417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953) * (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) = (-18909494037596869675945820348137307839703672681244920744217025203247909775315745755385196701046662380766617133780470606230757090900693014415191658137072659755 : Int) * 417302671384671817931182757380711760265966910890858330238425905886300622467034041149928005633853475375318921559955687869514407797492953 * 268266332153965886616877088681247155613440306699733920771915054811525517722345234816815325063431476334411982883080681485715828423985329458072131203779002368 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) = N3.frac (-18909494037596869675945820348137307839703672681244920744217025203247909775315745755385196701046662380766617133780470606230757090900693014415191658137072659755) (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (810360773466 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18909494037596869675945820348137307839703672681244920744217025203247909775315745755385196701046662380766617133780470606230757090900693014415191658137072659755 : Int) * 810360773466 + (1 : Int) * 61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008) * (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) = (-18909494037520398152697581393739129863317570936965670818068998205754866270321576792487261595132735596043335878220238666234170467642719753747840634182919482667 : Int) * 61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 * 810360773466 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) + ((q11EdgeS004G025082P02LogUp - q11EdgeS004G025082P02LogDown) / q11EdgeS004G025082P02LogDown)) = N3.frac (-18909494037520398152697581393739129863317570936965670818068998205754866270321576792487261595132735596043335878220238666234170467642719753747840634182919482667) (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18909494037520398152697581393739129863317570936965670818068998205754866270321576792487261595132735596043335878220238666234170467642719753747840634182919482667 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008) * (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 : Int) = (31947377148149212561251595868838912611717264996471765488280522497627433170021591373845370091387689869448076125314679734955381610679449572600868993853616129965269480567262169 : Int) * 61969522727566119808498607485368092946704710847638535698312377661462394593861749242684340089652671033249168045991637423200356365940611104814662308072949547008 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) + ((q11EdgeS004G025082P02LogUp - q11EdgeS004G025082P02LogDown) / q11EdgeS004G025082P02LogDown)) + ((q11EdgeS004G025082P02LogK : Rat) * L2.hi)) = N3.frac (31947377148149212561251595868838912611717264996471765488280522497627433170021591373845370091387689869448076125314679734955381610679449572600868993853616129965269480567262169) (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1188739770958 : Int) * 29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 ≤ (31947377145456672937862406571451704683423194839538956314265909937732402737122859276817946421245697297095169284120829094548434325111700663945953361560522541351936100527977511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10052676420791338702406488466836875081987205957020960460433876419013819421313302184083838119413706940356179686796747871811594695126564872389431828045101580654526148730945536 rfl
  have hInt115 : (31947377145456672937862406571451704683423194839538956314265909937732402737122859276817946421245697297095169284120829094548434325111700663945953361560522541351936100527977511 : Int) * 1099511627776 < ((1188739770958 : Int)+1) * 29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19496694691825257428202359859544852588064707708578164304157520705020296653182847471584582714961994502957975913747055068175757850583336510445318494331602419345473851269054463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) + ((q11EdgeS004G025082P02LogK : Rat) * L2.lo))) = N3.frac (1188739770958) 1099511627776 := root129_rdn_cert (1188739770958 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1188739771059 : Int)-1) * 29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 < (31947377148149212561251595868838912611717264996471765488280522497627433170021591373845370091387689869448076125314679734955381610679449572600868993853616129965269480567262169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15594189323157251972728388827049873134332625778301180541453370985145082140858907086656096961689617895277668427679102886696655007350248115442002729330184925004427292934406143 rfl
  have hInt119 : (31947377148149212561251595868838912611717264996471765488280522497627433170021591373845370091387689869448076125314679734955381610679449572600868993853616129965269480567262169 : Int) * 1099511627776 ≤ (1188739771059 : Int) * 29549371112616596130608848326381727670051913665599124764591397124034116074496149655668420834375701443314155600543802939987352545709901382834750322376704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13955181789459344157880459499331854535719287887297944223138026138889033933637242569012323872686083548036487172864700053290697538359653267392747593046519074995572707065593856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) + ((q11EdgeS004G025082P02LogUp - q11EdgeS004G025082P02LogDown) / q11EdgeS004G025082P02LogDown)) + ((q11EdgeS004G025082P02LogK : Rat) * L2.hi))) = N3.frac (1188739771059) 1099511627776 := root129_rup_cert (1188739771059 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082P02LogPositive.lo = N3.frac (594369885479) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G025082P02LogPositive.hi = N3.frac (1188739771059) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1188739770958 : Int) * 549755813888 = (594369885479 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) + ((q11EdgeS004G025082P02LogK : Rat) * L2.lo))) = q11EdgeS004G025082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1188739771059 : Int) * 1099511627776 = (1188739771059 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082P02LogY * q11EdgeS004G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P02LogY) * q11EdgeS004G025082P02LogP6) / ((1 : Rat) - (q11EdgeS004G025082P02LogY ^ 2))))) + ((q11EdgeS004G025082P02LogUp - q11EdgeS004G025082P02LogDown) / q11EdgeS004G025082P02LogDown)) + ((q11EdgeS004G025082P02LogK : Rat) * L2.hi))) = q11EdgeS004G025082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082P02LogValue : QI := ⟨((594369885479 : Rat) / 549755813888), ((1188739771059 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082P02LogValue_exact : logI q11EdgeS004G025082P02LogArgument = q11EdgeS004G025082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P02LogArgument q11EdgeS004G025082P02LogK q11EdgeS004G025082P02LogPositive q11EdgeS004G025082P02LogValue q11EdgeS004G025082P02LogK_exact q11EdgeS004G025082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P02LogArgument = N3.frac (104378088970947729075710004189256665417420281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (104378088970947729075710004189256665417420281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104378088970947729075710004189256665417420280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P02LogPositive.lo = N3.frac (594369885479) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G025082P02LogPositive.hi = N3.frac (1188739771059) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082P02LogValue.lo = N3.frac (594369885479) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G025082P02LogValue.hi = N3.frac (1188739771059) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (594369885479 : Int) * 549755813888 = (594369885479 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G025082P02LogPositive.lo = q11EdgeS004G025082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1188739771059 : Int) * 1099511627776 = (1188739771059 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082P02LogPositive.hi = q11EdgeS004G025082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P02AtanMagnitude : Rat := ((8914145934985128233909 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082P02AtanReduced : Rat := ((4991602069550000000000 : Rat) / 8914145934985128233909)
def q11EdgeS004G025082P02AtanRatio : Rat := ((1069058204114871766091 : Rat) / 22819893939520256467818)
def q11EdgeS004G025082P02AtanDown : Rat := ((25754763131 : Rat) / 549755813888)
def q11EdgeS004G025082P02AtanUp : Rat := ((51509526263 : Rat) / 1099511627776)
def q11EdgeS004G025082P02AtanIndex : Nat := 2
theorem q11EdgeS004G025082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P02AtanArgument = q11EdgeS004G025082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P02AtanArgument = N3.frac (8914145934985128233909) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (8914145934985128233909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8914145934985128233909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P02AtanMagnitude = N3.frac (8914145934985128233909) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8914145934985128233909 : Int) * 4991602069550000000000 = (8914145934985128233909 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P02AtanArgument = q11EdgeS004G025082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P02AtanMagnitude = q11EdgeS004G025082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P02AtanMagnitude = N3.frac (8914145934985128233909) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (8914145934985128233909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3922543865435128233908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (8914145934985128233909 : Int) = (4991602069550000000000 : Int) * 1 * (8914145934985128233909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P02AtanMagnitude) = N3.frac (4991602069550000000000) (8914145934985128233909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P02AtanReduced = N3.frac (4991602069550000000000) (8914145934985128233909) := rfl
  have hInt14 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 8914145934985128233909 = (4991602069550000000000 : Int) * 8914145934985128233909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P02AtanMagnitude) = q11EdgeS004G025082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P02AtanIndex_exact : atIdx q11EdgeS004G025082P02AtanReduced = q11EdgeS004G025082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P02AtanReduced = N3.frac (4991602069550000000000) (8914145934985128233909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8914145934985128233909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8914145934985128233908 rfl
  have hInt12 : (1 : Int) * 8914145934985128233909 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31018670621414871766091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8914145934985128233909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8914145934985128233908 rfl
  have hInt24 : (3 : Int) * 8914145934985128233909 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13190378751444615298273 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8914145934985128233909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8914145934985128233908 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4991602069550000000000 : Int) * 8 < (5 : Int) * 8914145934985128233909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4637913118525641169544 rfl
  have hBridge37 : q11EdgeS004G025082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G025082P02AtanIndex]
theorem q11EdgeS004G025082P02AtanRatio_exact : (q11EdgeS004G025082P02AtanReduced - (q11EdgeS004G025082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P02AtanReduced * ((q11EdgeS004G025082P02AtanIndex : Rat) / 4)) = q11EdgeS004G025082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P02AtanReduced = N3.frac (4991602069550000000000) (8914145934985128233909) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G025082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17828291869970256467818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 2 - (1 : Int) * 8914145934985128233909) * (17828291869970256467818 : Int) = (1069058204114871766091 : Int) * 8914145934985128233909 * 2 := rfl
  have hBridge16 : (q11EdgeS004G025082P02AtanReduced - ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1069058204114871766091) (17828291869970256467818) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (1 : Int) * (8914145934985128233909 : Int) = (2495801034775000000000 : Int) * 8914145934985128233909 * 2 := rfl
  have hBridge22 : (q11EdgeS004G025082P02AtanReduced * ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2495801034775000000000) (8914145934985128233909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8914145934985128233909 + (2495801034775000000000 : Int) * 1) * (8914145934985128233909 : Int) = (11409946969760128233909 : Int) * 1 * 8914145934985128233909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P02AtanReduced * ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11409946969760128233909) (8914145934985128233909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17828291869970256467818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8914145934985128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22819893939520256467818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11409946969760128233909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1069058204114871766091 : Int) * 8914145934985128233909 * (22819893939520256467818 : Int) = (1069058204114871766091 : Int) * 17828291869970256467818 * (11409946969760128233909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P02AtanReduced - ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P02AtanReduced * ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1069058204114871766091) (22819893939520256467818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P02AtanRatio = N3.frac (1069058204114871766091) (22819893939520256467818) := rfl
  have hInt35 : (22819893939520256467818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22819893939520256467818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1069058204114871766091 : Int) * 22819893939520256467818 = (1069058204114871766091 : Int) * 22819893939520256467818 := rfl
  have hBridge38 : ((q11EdgeS004G025082P02AtanReduced - ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P02AtanReduced * ((q11EdgeS004G025082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P02AtanDown_exact : rdn q11EdgeS004G025082P02AtanRatio = q11EdgeS004G025082P02AtanDown := by
  have hBridge1 : q11EdgeS004G025082P02AtanRatio = N3.frac (1069058204114871766091) (22819893939520256467818) := rfl
  have hInt2 : 0 < (22819893939520256467818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51509526262 : Int) * 22819893939520256467818 ≤ (1069058204114871766091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19856626614172701707300 rfl
  have hInt4 : (1069058204114871766091 : Int) * 1099511627776 < ((51509526262 : Int)+1) * 22819893939520256467818 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2963267325347554760517 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P02AtanRatio) = N3.frac (51509526262) 1099511627776 := root129_rdn_cert (51509526262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51509526262 : Int) * 549755813888 = (25754763131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P02AtanRatio) = q11EdgeS004G025082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P02AtanUp_exact : rup q11EdgeS004G025082P02AtanRatio = q11EdgeS004G025082P02AtanUp := by
  have hBridge1 : q11EdgeS004G025082P02AtanRatio = N3.frac (1069058204114871766091) (22819893939520256467818) := rfl
  have hInt2 : 0 < (22819893939520256467818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51509526263 : Int)-1) * 22819893939520256467818 < (1069058204114871766091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19856626614172701707299 rfl
  have hInt4 : (1069058204114871766091 : Int) * 1099511627776 ≤ (51509526263 : Int) * 22819893939520256467818 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2963267325347554760518 rfl
  have hBridge5 : (rup q11EdgeS004G025082P02AtanRatio) = N3.frac (51509526263) 1099511627776 := root129_rup_cert (51509526263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P02AtanUp = N3.frac (51509526263) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51509526263 : Int) * 1099511627776 = (51509526263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P02AtanRatio) = q11EdgeS004G025082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P02AtanH0 : Rat := ((8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G025082P02AtanH1 : Rat := ((9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G025082P02AtanH2 : Rat := ((19101700376236436048179218478770142015537406045839481351969787939966484717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G025082P02AtanH3 : Rat := ((9027632717924834645939366385173964478338536480719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G025082P02AtanH4 : Rat := ((3318576233524824978133535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G025082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P02AtanP1 : Rat := ((663307823933916923161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G025082P02AtanP2 : Rat := ((439977269291948132201763196372509178231921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G025082P02AtanP3 : Rat := ((291840365074429084597582671204842108875876915757571218394422281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G025082P02AtanP4 : Rat := ((193579997493599444876799168145472790447144549293278498260719108226053086195663350241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G025082P02AtanP5 : Rat := ((128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G025082P02AtanP6 : Rat := ((85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G025082P02AtanH6_exact : hsum (-q11EdgeS004G025082P02AtanDown ^ 2) 6 0 = q11EdgeS004G025082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge8 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (-663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P02AtanH5_exact : hsum (-q11EdgeS004G025082P02AtanDown ^ 2) 5 1 = q11EdgeS004G025082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge8 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (-663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-663307823933916923161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH6)) = q11EdgeS004G025082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P02AtanDown ^ 2) 5 0 q11EdgeS004G025082P02AtanH6 q11EdgeS004G025082P02AtanH5 q11EdgeS004G025082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_06d7d76cedb7430d : q11EdgeS004G025082P02AtanH4 = N3.frac (3318576233524824978133535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanH4_exact : hsum (-q11EdgeS004G025082P02AtanDown ^ 2) 4 2 = q11EdgeS004G025082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge8 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (-663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P02AtanH4 = N3.frac (3318576233524824978133535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06d7d76cedb7430d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-663307823933916923161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-663307823933916923161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH5) = N3.frac (-663307823933916923161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-663307823933916923161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318576233524824978133535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH5)) = N3.frac (3318576233524824978133535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318576233524824978133535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318576233524824978133535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH5)) = q11EdgeS004G025082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P02AtanDown ^ 2) 4 1 q11EdgeS004G025082P02AtanH5 q11EdgeS004G025082P02AtanH4 q11EdgeS004G025082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ccd3801db3fca68 : q11EdgeS004G025082P02AtanH3 = N3.frac (9027632717924834645939366385173964478338536480719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanH3_exact : hsum (-q11EdgeS004G025082P02AtanDown ^ 2) 3 3 = q11EdgeS004G025082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge8 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (-663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P02AtanH3 = N3.frac (9027632717924834645939366385173964478338536480719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ccd3801db3fca68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P02AtanH4 = N3.frac (3318576233524824978133535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06d7d76cedb7430d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-663307823933916923161 : Int) * (3318576233524824978133535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2201237580018165777990502465433815111792304135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH4) = N3.frac (-2201237580018165777990502465433815111792304135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2201237580018165777990502465433815111792304135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027632717924834645939366385173964478338536480719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH4)) = N3.frac (9027632717924834645939366385173964478338536480719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027632717924834645939366385173964478338536480719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027632717924834645939366385173964478338536480719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH4)) = q11EdgeS004G025082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P02AtanDown ^ 2) 3 2 q11EdgeS004G025082P02AtanH4 q11EdgeS004G025082P02AtanH3 q11EdgeS004G025082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6482eb64f051f66d : q11EdgeS004G025082P02AtanH2 = N3.frac (19101700376236436048179218478770142015537406045839481351969787939966484717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanH2_exact : hsum (-q11EdgeS004G025082P02AtanDown ^ 2) 2 4 = q11EdgeS004G025082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge8 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (-663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P02AtanH2 = N3.frac (19101700376236436048179218478770142015537406045839481351969787939966484717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6482eb64f051f66d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P02AtanH3 = N3.frac (9027632717924834645939366385173964478338536480719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ccd3801db3fca68
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-663307823933916923161 : Int) * (9027632717924834645939366385173964478338536480719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5988099413401354117984954292354507731413605003366035788145841681032759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH3) = N3.frac (-5988099413401354117984954292354507731413605003366035788145841681032759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5988099413401354117984954292354507731413605003366035788145841681032759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19101700376236436048179218478770142015537406045839481351969787939966484717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH3)) = N3.frac (19101700376236436048179218478770142015537406045839481351969787939966484717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19101700376236436048179218478770142015537406045839481351969787939966484717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19101700376236436048179218478770142015537406045839481351969787939966484717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH3)) = q11EdgeS004G025082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P02AtanDown ^ 2) 2 3 q11EdgeS004G025082P02AtanH3 q11EdgeS004G025082P02AtanH2 q11EdgeS004G025082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93f91dada08eafd2 : q11EdgeS004G025082P02AtanH1 = N3.frac (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanH1_exact : hsum (-q11EdgeS004G025082P02AtanDown ^ 2) 1 5 = q11EdgeS004G025082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge8 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (-663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P02AtanH1 = N3.frac (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93f91dada08eafd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P02AtanH2 = N3.frac (19101700376236436048179218478770142015537406045839481351969787939966484717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6482eb64f051f66d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-663307823933916923161 : Int) * (19101700376236436048179218478770142015537406045839481351969787939966484717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12670307309999072570914528958170276295721555009838529893257704549758484510119185079361769830437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH2) = N3.frac (-12670307309999072570914528958170276295721555009838529893257704549758484510119185079361769830437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12670307309999072570914528958170276295721555009838529893257704549758484510119185079361769830437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH2)) = N3.frac (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH2)) = q11EdgeS004G025082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P02AtanDown ^ 2) 1 4 q11EdgeS004G025082P02AtanH2 q11EdgeS004G025082P02AtanH1 q11EdgeS004G025082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b396e26f9331fdeb : q11EdgeS004G025082P02AtanH0 = N3.frac (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanH0_exact : hsum (-q11EdgeS004G025082P02AtanDown ^ 2) 0 6 = q11EdgeS004G025082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge8 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (-663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P02AtanH0 = N3.frac (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b396e26f9331fdeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P02AtanH1 = N3.frac (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93f91dada08eafd2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-663307823933916923161 : Int) * (9624302452411294463234749809423988678259449239216465959516246424491896918914255171469549208340443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6383875116590795764947018184428043391425805332147844267723831696320760475178762004742735490696546556642578885559700323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH1) = N3.frac (-6383875116590795764947018184428043391425805332147844267723831696320760475178762004742735490696546556642578885559700323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6383875116590795764947018184428043391425805332147844267723831696320760475178762004742735490696546556642578885559700323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH1)) = N3.frac (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P02AtanDown ^ 2)) * q11EdgeS004G025082P02AtanH1)) = q11EdgeS004G025082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P02AtanDown ^ 2) 0 5 q11EdgeS004G025082P02AtanH1 q11EdgeS004G025082P02AtanH0 q11EdgeS004G025082P02AtanH1_exact hBridge33
theorem q11EdgeS004G025082P02AtanP0_exact : (q11EdgeS004G025082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb4d7c4e48f99291 : q11EdgeS004G025082P02AtanP1 = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanP1_exact : (q11EdgeS004G025082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P02AtanP1 = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb4d7c4e48f99291
  have hBridge2 : q11EdgeS004G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge10 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (663307823933916923161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02AtanP0 * (q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (663307823933916923161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (663307823933916923161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P02AtanP0 * (q11EdgeS004G025082P02AtanDown ^ 2)) = q11EdgeS004G025082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02AtanDown ^ 2) 0 q11EdgeS004G025082P02AtanP0 q11EdgeS004G025082P02AtanP1 q11EdgeS004G025082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d07f9fd99f6a40e8 : q11EdgeS004G025082P02AtanP2 = N3.frac (439977269291948132201763196372509178231921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanP2_exact : (q11EdgeS004G025082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P02AtanP2 = N3.frac (439977269291948132201763196372509178231921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d07f9fd99f6a40e8
  have hBridge2 : q11EdgeS004G025082P02AtanP1 = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb4d7c4e48f99291
  have hBridge3 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge10 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (663307823933916923161 : Int) * (663307823933916923161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (439977269291948132201763196372509178231921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02AtanP1 * (q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (439977269291948132201763196372509178231921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (439977269291948132201763196372509178231921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (439977269291948132201763196372509178231921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P02AtanP1 * (q11EdgeS004G025082P02AtanDown ^ 2)) = q11EdgeS004G025082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02AtanDown ^ 2) 1 q11EdgeS004G025082P02AtanP1 q11EdgeS004G025082P02AtanP2 q11EdgeS004G025082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b08b8e62f86f7495 : q11EdgeS004G025082P02AtanP3 = N3.frac (291840365074429084597582671204842108875876915757571218394422281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanP3_exact : (q11EdgeS004G025082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P02AtanP3 = N3.frac (291840365074429084597582671204842108875876915757571218394422281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b08b8e62f86f7495
  have hBridge2 : q11EdgeS004G025082P02AtanP2 = N3.frac (439977269291948132201763196372509178231921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d07f9fd99f6a40e8
  have hBridge3 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge10 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (439977269291948132201763196372509178231921 : Int) * (663307823933916923161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (291840365074429084597582671204842108875876915757571218394422281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02AtanP2 * (q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (291840365074429084597582671204842108875876915757571218394422281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291840365074429084597582671204842108875876915757571218394422281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (291840365074429084597582671204842108875876915757571218394422281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P02AtanP2 * (q11EdgeS004G025082P02AtanDown ^ 2)) = q11EdgeS004G025082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02AtanDown ^ 2) 2 q11EdgeS004G025082P02AtanP2 q11EdgeS004G025082P02AtanP3 q11EdgeS004G025082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0cf94931a20d417b : q11EdgeS004G025082P02AtanP4 = N3.frac (193579997493599444876799168145472790447144549293278498260719108226053086195663350241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanP4_exact : (q11EdgeS004G025082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P02AtanP4 = N3.frac (193579997493599444876799168145472790447144549293278498260719108226053086195663350241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0cf94931a20d417b
  have hBridge2 : q11EdgeS004G025082P02AtanP3 = N3.frac (291840365074429084597582671204842108875876915757571218394422281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b08b8e62f86f7495
  have hBridge3 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge10 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291840365074429084597582671204842108875876915757571218394422281 : Int) * (663307823933916923161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (193579997493599444876799168145472790447144549293278498260719108226053086195663350241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02AtanP3 * (q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (193579997493599444876799168145472790447144549293278498260719108226053086195663350241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193579997493599444876799168145472790447144549293278498260719108226053086195663350241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (193579997493599444876799168145472790447144549293278498260719108226053086195663350241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P02AtanP3 * (q11EdgeS004G025082P02AtanDown ^ 2)) = q11EdgeS004G025082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02AtanDown ^ 2) 3 q11EdgeS004G025082P02AtanP3 q11EdgeS004G025082P02AtanP4 q11EdgeS004G025082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac098c3375b8aa9b : q11EdgeS004G025082P02AtanP5 = N3.frac (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanP5_exact : (q11EdgeS004G025082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P02AtanP5 = N3.frac (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac098c3375b8aa9b
  have hBridge2 : q11EdgeS004G025082P02AtanP4 = N3.frac (193579997493599444876799168145472790447144549293278498260719108226053086195663350241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0cf94931a20d417b
  have hBridge3 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge10 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193579997493599444876799168145472790447144549293278498260719108226053086195663350241 : Int) * (663307823933916923161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02AtanP4 * (q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P02AtanP4 * (q11EdgeS004G025082P02AtanDown ^ 2)) = q11EdgeS004G025082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02AtanDown ^ 2) 4 q11EdgeS004G025082P02AtanP4 q11EdgeS004G025082P02AtanP5 q11EdgeS004G025082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7faa3e9dac666d91 : q11EdgeS004G025082P02AtanP6 = N3.frac (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanP6_exact : (q11EdgeS004G025082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P02AtanP6 = N3.frac (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7faa3e9dac666d91
  have hBridge2 : q11EdgeS004G025082P02AtanP5 = N3.frac (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac098c3375b8aa9b
  have hBridge3 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25754763131 : Int) * (25754763131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (663307823933916923161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P02AtanDown ^ 2) = (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanDown) := pow_two q11EdgeS004G025082P02AtanDown
  have hBridge10 : (q11EdgeS004G025082P02AtanDown ^ 2) = N3.frac (663307823933916923161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128403126894612539859974644781102407765774878464082900088217630205854144028632072008146474221447827831801 : Int) * (663307823933916923161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P02AtanP5 * (q11EdgeS004G025082P02AtanDown ^ 2)) = N3.frac (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P02AtanP5 * (q11EdgeS004G025082P02AtanDown ^ 2)) = q11EdgeS004G025082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P02AtanDown ^ 2) 5 q11EdgeS004G025082P02AtanP5 q11EdgeS004G025082P02AtanP6 q11EdgeS004G025082P02AtanP5_exact hBridge19
def q11EdgeS004G025082P02AtanSeries : QI := ⟨((883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269 : Rat) / (45045 * 2 ^ 507)), ((883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G025082P02AtanShifted : QI := ⟨((918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G025082P02AtanPositive : QI := ⟨((381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G025082P02AtanValue : QI := ⟨((1165850995763 : Rat) / 1099511627776), ((1165850995765 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_67c3b79778ca30eb : q11EdgeS004G025082P02AtanSeries.lo = N3.frac (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_052809ce9431c9e2 : q11EdgeS004G025082P02AtanSeries.hi = N3.frac (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanSeries_exact : atser q11EdgeS004G025082P02AtanRatio = q11EdgeS004G025082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P02AtanRatio q11EdgeS004G025082P02AtanDown q11EdgeS004G025082P02AtanUp q11EdgeS004G025082P02AtanH0 q11EdgeS004G025082P02AtanP6 q11EdgeS004G025082P02AtanSeries
    q11EdgeS004G025082P02AtanDown_exact q11EdgeS004G025082P02AtanUp_exact q11EdgeS004G025082P02AtanH0_exact q11EdgeS004G025082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P02AtanDown = N3.frac (25754763131) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P02AtanUp = N3.frac (51509526263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P02AtanH0 = N3.frac (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b396e26f9331fdeb
  have hBridge7 : q11EdgeS004G025082P02AtanP6 = N3.frac (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7faa3e9dac666d91
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25754763131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25754763131 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25754763131 : Int) * (8731405018995848914350052914423419754023057175286269608816489713629210499572042663182484949192582345948635244244879815837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (224875268065062644261349119628291389203850121861967820891672721821418338779016135660091314494427528022119398208245210616444837505647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanH0) = N3.frac (224875268065062644261349119628291389203850121861967820891672721821418338779016135660091314494427528022119398208245210616444837505647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25754763131 : Int) * (85170798686776047436688498398226339664615515560361679005207167742086138801566586592864281858526528318695689802585451749242961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2193553745856002963776331995278392288587322585444559775468566320780812604632735649423419914096771189527771169736240461188382069124070891 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanP6) = N3.frac (2193553745856002963776331995278392288587322585444559775468566320780812604632735649423419914096771189527771169736240461188382069124070891) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2193553745856002963776331995278392288587322585444559775468566320780812604632735649423419914096771189527771169736240461188382069124070891 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2193553745856002963776331995278392288587322585444559775468566320780812604632735649423419914096771189527771169736240461188382069124070891 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanP6) / (13 : Rat)) = N3.frac (2193553745856002963776331995278392288587322585444559775468566320780812604632735649423419914096771189527771169736240461188382069124070891) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((224875268065062644261349119628291389203850121861967820891672721821418338779016135660091314494427528022119398208245210616444837505647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2193553745856002963776331995278392288587322585444559775468566320780812604632735649423419914096771189527771169736240461188382069124070891 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanH0) - ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanP6) / (13 : Rat))) = N3.frac (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((224875268065062644261349119628291389203850121861967820891672721821418338779016135660091314494427528022119398208245210616444837505647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2193553745856002963776331995278392288587322585444559775468566320780812604632735649423419914096771189527771169736240461188382069124070891 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (883536932708999742099167949444222199131871028157609810397458448098114610312858328911833930116700924592180774608474935360636402102219598188446522441794408899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanH0) + ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanP6) / (13 : Rat))) = N3.frac (883536932708999742099167949444222199131871028157609810397458448098114610312858328911833930116700924592180774608474935360636402102219598188446522441794408899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51509526263 : Int) * 549755813888 - (25754763131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G025082P02AtanUp - q11EdgeS004G025082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((883536932708999742099167949444222199131871028157609810397458448098114610312858328911833930116700924592180774608474935360636402102219598188446522441794408899 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanH0) + ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P02AtanUp - q11EdgeS004G025082P02AtanDown)) = N3.frac (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082P02AtanSeries.lo = N3.frac (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67c3b79778ca30eb
  have hBridge52 : q11EdgeS004G025082P02AtanSeries.hi = N3.frac (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_052809ce9431c9e2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanH0) - ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanP6) / (13 : Rat))) = q11EdgeS004G025082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanH0) + ((q11EdgeS004G025082P02AtanDown * q11EdgeS004G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P02AtanUp - q11EdgeS004G025082P02AtanDown)) = q11EdgeS004G025082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2884d89161165517 : q11EdgeS004G025082P02AtanShifted.lo = N3.frac (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd10fac35592d103 : q11EdgeS004G025082P02AtanShifted.hi = N3.frac (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanShifted_exact : atanS q11EdgeS004G025082P02AtanReduced = q11EdgeS004G025082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P02AtanReduced q11EdgeS004G025082P02AtanRatio q11EdgeS004G025082P02AtanIndex q11EdgeS004G025082P02AtanSeries q11EdgeS004G025082P02AtanShifted
    q11EdgeS004G025082P02AtanIndex_exact q11EdgeS004G025082P02AtanRatio_exact q11EdgeS004G025082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P02AtanSeries.lo = N3.frac (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67c3b79778ca30eb
  have hBridge9 : q11EdgeS004G025082P02AtanSeries.hi = N3.frac (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_052809ce9431c9e2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (883536932708999726897840490662121660161890300878351250487312930967315366315693725900802580011842874087880769917850591933182195830073202152958783411983134269 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G025082P02AtanSeries.lo) = N3.frac (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (883536932726165167324873988270221228333046952991892720960976957069116896109528845266220690658487934896440417655459115550133931561243701467801202716650590659 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G025082P02AtanSeries.hi) = N3.frac (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P02AtanShifted.lo = N3.frac (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2884d89161165517
  have hBridge21 : q11EdgeS004G025082P02AtanShifted.hi = N3.frac (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd10fac35592d103
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G025082P02AtanSeries.lo) = q11EdgeS004G025082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G025082P02AtanSeries.hi) = q11EdgeS004G025082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7242fe43172f0c98 : q11EdgeS004G025082P02AtanPositive.lo = N3.frac (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f67991306fe8e88 : q11EdgeS004G025082P02AtanPositive.hi = N3.frac (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P02AtanPositive_exact : atanP q11EdgeS004G025082P02AtanMagnitude = q11EdgeS004G025082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P02AtanMagnitude q11EdgeS004G025082P02AtanReduced q11EdgeS004G025082P02AtanShifted q11EdgeS004G025082P02AtanPositive
    q11EdgeS004G025082P02AtanReduced_exact q11EdgeS004G025082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P02AtanMagnitude = N3.frac (8914145934985128233909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (8914145934985128233909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3922543865435128233908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P02AtanShifted.lo = N3.frac (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2884d89161165517
  have hBridge24 : q11EdgeS004G025082P02AtanShifted.hi = N3.frac (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd10fac35592d103
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (183758341223552204971443708790551250395231011264075695686064068019822122434340347374249761736996350568825224658983239519714583775339200024748324376111975243762701422554743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P02AtanShifted.hi) = N3.frac (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (918791706116124000888912280769211823425472616445736853163143840527768640675649347592461951552584742310781529187752050338852494974275401133314173246052748404153324208412589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P02AtanShifted.lo) = N3.frac (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P02AtanPositive.lo = N3.frac (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7242fe43172f0c98
  have hBridge46 : q11EdgeS004G025082P02AtanPositive.hi = N3.frac (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f67991306fe8e88
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P02AtanShifted.hi) = q11EdgeS004G025082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P02AtanShifted.lo) = q11EdgeS004G025082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P02AtanValue_exact : atanI q11EdgeS004G025082P02AtanArgument = q11EdgeS004G025082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P02AtanArgument q11EdgeS004G025082P02AtanMagnitude q11EdgeS004G025082P02AtanPositive q11EdgeS004G025082P02AtanValue
    q11EdgeS004G025082P02AtanMagnitude_exact q11EdgeS004G025082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P02AtanArgument = N3.frac (8914145934985128233909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (8914145934985128233909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8914145934985128233909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P02AtanPositive.lo = N3.frac (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7242fe43172f0c98
  have hBridge10 : q11EdgeS004G025082P02AtanPositive.hi = N3.frac (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f67991306fe8e88
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1165850995763 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70418932071435846652059127529116908943447485564210234961252799179779789191409727583029263150382435898516848660004973977701677646350229338004504465370553553964986875772928 rfl
  have hInt13 : (381704866258393520857974470600693829119647719544809230043618117689958569806497095316390031908020430473329971288229970793035152930220665585776670056959678665990348375593353 : Int) * 1099511627776 < ((1165850995763 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289566126357962860708156033343928022237213258976829446294301057450811877944939308854267859185604753454172825867646255022811484758702035139747408438104646446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P02AtanPositive.lo) = N3.frac (1165850995763) 1099511627776 := root129_rdn_cert (1165850995763 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1165850995765 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 352096266206126102312680393820448958868279926376151534747038182437052512976660774202370640037451193462251861150415843601289726773345232841135103838176816577758799956279295 rfl
  have hInt17 : (1908524331293604628267178242647748541832926416620513898764783606634660812559926712276501808350907888810926878606713680958713430416715207644323627979431827756555722604914771 : Int) * 1099511627776 ≤ (1165850995765 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1447829025940867434488395410544775697035023796329046871530731100715905822705084407984114971642484753301196511487840301401276085251916089547624460679199183422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G025082P02AtanPositive.hi) = N3.frac (1165850995765) 1099511627776 := root129_rup_cert (1165850995765 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P02AtanValue.lo = N3.frac (1165850995763) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G025082P02AtanValue.hi = N3.frac (1165850995765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1165850995763 : Int) * 1099511627776 = (1165850995763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P02AtanPositive.lo) = q11EdgeS004G025082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1165850995765 : Int) * 1099511627776 = (1165850995765 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P02AtanPositive.hi) = q11EdgeS004G025082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P02 : EV := ⟨⟨((55315176631 : Rat) / 274877906944), ((110630353301 : Rat) / 549755813888)⟩, ⟨((594369885479 : Rat) / 1099511627776), ((1188739771059 : Rat) / 2199023255552)⟩, ⟨((1165850995763 : Rat) / 1099511627776), ((1165850995765 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G025082P02AtU_exact : edge q11EdgeS004G025082P02U q11EdgeS004G025082Y = q11EdgeS004G025082P02 := by
  refine q11Edge082_exact q11EdgeS004G025082P02U q11EdgeS004G025082Y q11EdgeS004G025082P02LogArgument q11EdgeS004G025082P02AtanArgument q11EdgeS004G025082P02LogValue q11EdgeS004G025082P02AtanValue q11EdgeS004G025082P02
    q11EdgeS004G025082P02LogArgument_exact q11EdgeS004G025082P02AtanArgument_exact q11EdgeS004G025082P02LogValue_exact q11EdgeS004G025082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P02U = N3.frac (8914145934985128233909) (5950252330075164205000) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (5950252330075164205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950252330075164204999 rfl
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (8914145934985128233909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8914145934985128233909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P02LogValue.lo = N3.frac (594369885479) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G025082P02LogValue.hi = N3.frac (1188739771059) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (594369885479 : Int) * (1099511627776 : Int) = (594369885479 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.lo) = N3.frac (594369885479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1188739771059 : Int) * (2199023255552 : Int) = (1188739771059 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.hi) = N3.frac (1188739771059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P02AtanValue.lo = N3.frac (1165850995763) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G025082P02AtanValue.hi = N3.frac (1165850995765) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((594369885479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-505141742297 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.lo) - (1 : Rat)) = N3.frac (-505141742297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8914145934985128233909 : Int) * (-505141742297 : Int) * (6542371625118880635470038958080000 : Int) = (-4502907208688107762860758814948973 : Int) * 5950252330075164205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.lo) - (1 : Rat))) = N3.frac (-4502907208688107762860758814948973) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (1165850995763 : Int) * (10222455664248250992921935872 : Int) = (9092912880058623564557265625 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.lo) = N3.frac (9092912880058623564557265625) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4502907208688107762860758814948973 : Int) * 10222455664248250992921935872 + (9092912880058623564557265625 : Int) * 6542371625118880635470038958080000) * (6542371625118880635470038958080000 : Int) = (1316557034549411318455891185051027 : Int) * 6542371625118880635470038958080000 * 10222455664248250992921935872 := rfl
  have hBridge57 : ((q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.lo)) = N3.frac (1316557034549411318455891185051027) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1188739771059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1010283484493 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1010283484493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8914145934985128233909 : Int) * (-1010283484493 : Int) * (13084743250237761270940077916160000 : Int) = (-9005814416475886786288019678273137 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.hi) - (1 : Rat))) = N3.frac (-9005814416475886786288019678273137) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (1165850995765 : Int) * (10222455664248250992921935872 : Int) = (9092912880074222321024609375 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.hi) = N3.frac (9092912880074222321024609375) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9005814416475886786288019678273137 : Int) * 10222455664248250992921935872 + (9092912880074222321024609375 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (2633114070019117784623480321726863 : Int) * 13084743250237761270940077916160000 * 10222455664248250992921935872 := rfl
  have hBridge77 : ((q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.hi)) = N3.frac (2633114070019117784623480321726863) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6542371625118880635470038958080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (221260706524 : Int) * 6542371625118880635470038958080000 ≤ (1316557034549411318455891185051027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 993114561872313033598715876605952 rfl
  have hInt80 : (1316557034549411318455891185051027 : Int) * 1099511627776 < ((221260706524 : Int)+1) * 6542371625118880635470038958080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5549257063246567601871323081474047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.lo))) = N3.frac (221260706524) 1099511627776 := root129_rdn_cert (221260706524 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((221260706602 : Int)-1) * 13084743250237761270940077916160000 < (2633114070019117784623480321726863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6336214750280384552650079823986687 rfl
  have hInt84 : (2633114070019117784623480321726863 : Int) * 1099511627776 ≤ (221260706602 : Int) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6748528499957376718289998092173312 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.hi))) = N3.frac (221260706602) 1099511627776 := root129_rup_cert (221260706602 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P02.g.lo = N3.frac (55315176631) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (221260706524 : Int) * 274877906944 = (55315176631 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.lo))) = q11EdgeS004G025082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P02.g.hi = N3.frac (110630353301) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (221260706602 : Int) * 549755813888 = (110630353301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P02AtanValue.hi))) = q11EdgeS004G025082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P02.l.lo = N3.frac (594369885479) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (594369885479 : Int) * 1099511627776 = (594369885479 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.lo) = q11EdgeS004G025082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P02.l.hi = N3.frac (1188739771059) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1188739771059 : Int) * 2199023255552 = (1188739771059 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P02LogValue.hi) = q11EdgeS004G025082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P02.a.lo = N3.frac (1165850995763) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1165850995763 : Int) * 1099511627776 = (1165850995763 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G025082P02AtanValue.lo = q11EdgeS004G025082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P02.a.hi = N3.frac (1165850995765) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1165850995765 : Int) * 1099511627776 = (1165850995765 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G025082P02AtanValue.hi = q11EdgeS004G025082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P02_exact : edge (q11EdgeS004G025082X - pinnedEdge 2) q11EdgeS004G025082Y = q11EdgeS004G025082P02 := by
  rw [q11EdgeS004G025082P02U_exact]
  exact q11EdgeS004G025082P02AtU_exact

end Li2Lean.P0.Q11Data
end
