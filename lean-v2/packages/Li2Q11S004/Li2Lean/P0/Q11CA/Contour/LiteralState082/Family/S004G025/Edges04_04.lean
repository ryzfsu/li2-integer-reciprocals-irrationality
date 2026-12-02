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
def q11EdgeS004G025082P04U : Rat := ((7426582852466337182659 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082P04LogArgument : Rat := ((80070224085282880389390612694866333530310281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082P04AtanArgument : Rat := ((7426582852466337182659 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082P04U_exact : q11EdgeS004G025082X - pinnedEdge 4 = q11EdgeS004G025082P04U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (24 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (7426582852466337182659 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 4) = N3.frac (7426582852466337182659) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P04U = N3.frac (7426582852466337182659) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7426582852466337182659 : Int) * 5950252330075164205000 = (7426582852466337182659 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 4) = q11EdgeS004G025082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P04LogArgument_exact : q11EdgeS004G025082P04U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P04LogArgument := by
  have hBridge1 : q11EdgeS004G025082P04U = N3.frac (7426582852466337182659) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7426582852466337182659 : Int) * (7426582852466337182659 : Int) * (35405502791564920871873344957713282025000000 : Int) = (55154132864547037352188112694866333530310281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082P04U * q11EdgeS004G025082P04U) = N3.frac (55154132864547037352188112694866333530310281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04U ^ 2) = (q11EdgeS004G025082P04U * q11EdgeS004G025082P04U) := pow_two q11EdgeS004G025082P04U
  have hBridge8 : (q11EdgeS004G025082P04U ^ 2) = N3.frac (55154132864547037352188112694866333530310281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((55154132864547037352188112694866333530310281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (80070224085282880389390612694866333530310281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P04U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (80070224085282880389390612694866333530310281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P04LogArgument = N3.frac (80070224085282880389390612694866333530310281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80070224085282880389390612694866333530310281 : Int) * 35405502791564920871873344957713282025000000 = (80070224085282880389390612694866333530310281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082P04U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P04AtanArgument_exact : q11EdgeS004G025082P04U / q11EdgeS004G025082Y = q11EdgeS004G025082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P04U = N3.frac (7426582852466337182659) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7426582852466337182659 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (7426582852466337182659 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P04U / q11EdgeS004G025082Y) = N3.frac (7426582852466337182659) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P04AtanArgument = N3.frac (7426582852466337182659) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7426582852466337182659 : Int) * 4991602069550000000000 = (7426582852466337182659 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P04U / q11EdgeS004G025082Y) = q11EdgeS004G025082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P04LogK : Int := 1
def q11EdgeS004G025082P04LogDown : Rat := ((1243283324327 : Rat) / 1099511627776)
def q11EdgeS004G025082P04LogUp : Rat := ((155410415541 : Rat) / 137438953472)
def q11EdgeS004G025082P04LogY : Rat := ((143771696551 : Rat) / 2342794952103)
theorem q11EdgeS004G025082P04LogK_exact : logRed q11EdgeS004G025082P04LogArgument = q11EdgeS004G025082P04LogK := by
  have hBridge1 : q11EdgeS004G025082P04LogArgument = N3.frac (80070224085282880389390612694866333530310281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5440229362168332794803336568813571183176121 : Int) * 80070224085282880389390612694866333530310281 + (-12303183114460170458853226173907600540473128 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P04LogArgument.num = (80070224085282880389390612694866333530310281 : Int) ∧ q11EdgeS004G025082P04LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (5440229362168332794803336568813571183176121) (-12303183114460170458853226173907600540473128) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 80070224085282880389390612694866333530310281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (80070224085282880389390612694866333530310281 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 80070224085282880389390612694866333530310281 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70811005583129841743746689915426564050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80070224085282880389390612694866333530310281 : Int) * 1 * (70811005583129841743746689915426564050000000 : Int) = (80070224085282880389390612694866333530310281 : Int) * 35405502791564920871873344957713282025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P04LogArgument / pow2z (1 : Int)) = N3.frac (80070224085282880389390612694866333530310281) (70811005583129841743746689915426564050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (70811005583129841743746689915426564050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70811005583129841743746689915426564049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (80070224085282880389390612694866333530310281 : Int) * 3 ≤ (4 : Int) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43033350076670725806814921577107255609069157 rfl
  have hBridge42 : (q11EdgeS004G025082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (70811005583129841743746689915426564050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70811005583129841743746689915426564049999999 rfl
  have hInt45 : (2 : Int) * 70811005583129841743746689915426564050000000 ≤ (80070224085282880389390612694866333530310281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98588661089588957680678458253745872490930843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 80070224085282880389390612694866333530310281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G025082P04LogDown_exact : rdn (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK) = q11EdgeS004G025082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogArgument = N3.frac (80070224085282880389390612694866333530310281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70811005583129841743746689915426564050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80070224085282880389390612694866333530310281 : Int) * 1 * (70811005583129841743746689915426564050000000 : Int) = (80070224085282880389390612694866333530310281 : Int) * 35405502791564920871873344957713282025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK) = N3.frac (80070224085282880389390612694866333530310281) (70811005583129841743746689915426564050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70811005583129841743746689915426564050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1243283324327 : Int) * 70811005583129841743746689915426564050000000 ≤ (80070224085282880389390612694866333530310281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67033669921982182572467346324997052307965056 rfl
  have hInt18 : (80070224085282880389390612694866333530310281 : Int) * 1099511627776 < ((1243283324327 : Int)+1) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3777335661147659171279343590429511742034943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK)) = N3.frac (1243283324327) 1099511627776 := root129_rdn_cert (1243283324327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P04LogDown = N3.frac (1243283324327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1243283324327 : Int) * 1099511627776 = (1243283324327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK)) = q11EdgeS004G025082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P04LogUp_exact : rup (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK) = q11EdgeS004G025082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogArgument = N3.frac (80070224085282880389390612694866333530310281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70811005583129841743746689915426564050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80070224085282880389390612694866333530310281 : Int) * 1 * (70811005583129841743746689915426564050000000 : Int) = (80070224085282880389390612694866333530310281 : Int) * 35405502791564920871873344957713282025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK) = N3.frac (80070224085282880389390612694866333530310281) (70811005583129841743746689915426564050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70811005583129841743746689915426564050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1243283324328 : Int)-1) * 70811005583129841743746689915426564050000000 < (80070224085282880389390612694866333530310281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67033669921982182572467346324997052307965055 rfl
  have hInt18 : (80070224085282880389390612694866333530310281 : Int) * 1099511627776 ≤ (1243283324328 : Int) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3777335661147659171279343590429511742034944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK)) = N3.frac (1243283324328) 1099511627776 := root129_rup_cert (1243283324328 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P04LogUp = N3.frac (155410415541) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1243283324328 : Int) * 137438953472 = (155410415541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P04LogArgument / pow2z q11EdgeS004G025082P04LogK)) = q11EdgeS004G025082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P04LogY_exact : logCoordinate q11EdgeS004G025082P04LogDown = q11EdgeS004G025082P04LogY := by
  have hBridge1 : q11EdgeS004G025082P04LogDown = N3.frac (1243283324327) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1243283324327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (143771696551 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P04LogDown - (1 : Rat)) = N3.frac (143771696551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1243283324327 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2342794952103 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P04LogDown + (1 : Rat)) = N3.frac (2342794952103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143771696551 : Int) * 1099511627776 * (2342794952103 : Int) = (143771696551 : Int) * 1099511627776 * (2342794952103 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P04LogDown - (1 : Rat)) / (q11EdgeS004G025082P04LogDown + (1 : Rat))) = N3.frac (143771696551) (2342794952103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P04LogDown = ((q11EdgeS004G025082P04LogDown - (1 : Rat)) / (q11EdgeS004G025082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P04LogDown = N3.frac (143771696551) (2342794952103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt23 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143771696551 : Int) * 2342794952103 = (143771696551 : Int) * 2342794952103 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P04LogDown = q11EdgeS004G025082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P04LogH0 : Rat := ((30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636 : Rat) / 30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855)
def q11EdgeS004G025082P04LogH1 : Rat := ((1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181 : Rat) / 5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095)
def q11EdgeS004G025082P04LogH2 : Rat := ((202640362959866843632710176809765981275361803835984483409152139863218509216 : Rat) / 1010475661979398415131820148495909287274142784825639921678741804307817465455)
def q11EdgeS004G025082P04LogH3 : Rat := ((36928480121503763100569328433078113869823920852575 : Rat) / 257742083065921020913009109989285244798646649161093)
def q11EdgeS004G025082P04LogH4 : Rat := ((747674108273514248555668 : Rat) / 6708396673732475411705411)
def q11EdgeS004G025082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P04LogP1 : Rat := ((20670300729152825295601 : Rat) / 5488688187599298064122609)
def q11EdgeS004G025082P04LogP2 : Rat := ((427261332233615821079165337157233533029951201 : Rat) / 30125698020692067379442623245500872768672984966881)
def q11EdgeS004G025082P04LogP3 : Rat := ((8831620227207316644156084242798188854885652932565417418479429966801 : Rat) / 165350562869356104294297842481148792463041546607831987183794113432188312529)
def q11EdgeS004G025082P04LogP4 : Rat := ((182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401 : Rat) / 907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161)
def q11EdgeS004G025082P04LogP5 : Rat := ((3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001 : Rat) / 4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049)
def q11EdgeS004G025082P04LogP6 : Rat := ((77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601 : Rat) / 27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841)
theorem q11EdgeS004G025082P04LogH6_exact : hsum (q11EdgeS004G025082P04LogY ^ 2) 6 0 = q11EdgeS004G025082P04LogH6 := by
  have hBridge1 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt2 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge6 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge8 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P04LogH5_exact : hsum (q11EdgeS004G025082P04LogY ^ 2) 5 1 = q11EdgeS004G025082P04LogH5 := by
  have hBridge1 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt2 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge6 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge8 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20670300729152825295601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5488688187599298064122609 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH6)) = q11EdgeS004G025082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 5 0 q11EdgeS004G025082P04LogH6 q11EdgeS004G025082P04LogH5 q11EdgeS004G025082P04LogH6_exact hBridge32
theorem q11EdgeS004G025082P04LogH4_exact : hsum (q11EdgeS004G025082P04LogY ^ 2) 4 2 = q11EdgeS004G025082P04LogH4 := by
  have hBridge1 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt2 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge6 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge8 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogH4 = N3.frac (747674108273514248555668) (6708396673732475411705411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60375570063592278705348699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20670300729152825295601 : Int) * (1 : Int) * (60375570063592278705348699 : Int) = (20670300729152825295601 : Int) * 5488688187599298064122609 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH5) = N3.frac (20670300729152825295601) (60375570063592278705348699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60375570063592278705348699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6708396673732475411705411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60375570063592278705348699 + (20670300729152825295601 : Int) * 9) * (6708396673732475411705411 : Int) = (747674108273514248555668 : Int) * 9 * 60375570063592278705348699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH5)) = N3.frac (747674108273514248555668) (6708396673732475411705411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6708396673732475411705411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6708396673732475411705411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (747674108273514248555668 : Int) * 6708396673732475411705411 = (747674108273514248555668 : Int) * 6708396673732475411705411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH5)) = q11EdgeS004G025082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 4 1 q11EdgeS004G025082P04LogH5 q11EdgeS004G025082P04LogH4 q11EdgeS004G025082P04LogH5_exact hBridge32
theorem q11EdgeS004G025082P04LogH3_exact : hsum (q11EdgeS004G025082P04LogY ^ 2) 3 3 = q11EdgeS004G025082P04LogH3 := by
  have hBridge1 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt2 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge6 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge8 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogH3 = N3.frac (36928480121503763100569328433078113869823920852575) (257742083065921020913009109989285244798646649161093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P04LogH4 = N3.frac (747674108273514248555668) (6708396673732475411705411) := rfl
  have hInt19 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6708396673732475411705411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36820297580845860130429872855612177828378092737299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20670300729152825295601 : Int) * (747674108273514248555668 : Int) * (36820297580845860130429872855612177828378092737299 : Int) = (15454648665414710019922225352276577349404016468 : Int) * 5488688187599298064122609 * 6708396673732475411705411 := rfl
  have hBridge23 : ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH4) = N3.frac (15454648665414710019922225352276577349404016468) (36820297580845860130429872855612177828378092737299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36820297580845860130429872855612177828378092737299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257742083065921020913009109989285244798646649161093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36820297580845860130429872855612177828378092737299 + (15454648665414710019922225352276577349404016468 : Int) * 7) * (257742083065921020913009109989285244798646649161093 : Int) = (36928480121503763100569328433078113869823920852575 : Int) * 7 * 36820297580845860130429872855612177828378092737299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH4)) = N3.frac (36928480121503763100569328433078113869823920852575) (257742083065921020913009109989285244798646649161093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257742083065921020913009109989285244798646649161093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257742083065921020913009109989285244798646649161093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36928480121503763100569328433078113869823920852575 : Int) * 257742083065921020913009109989285244798646649161093 = (36928480121503763100569328433078113869823920852575 : Int) * 257742083065921020913009109989285244798646649161093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH4)) = q11EdgeS004G025082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 3 2 q11EdgeS004G025082P04LogH4 q11EdgeS004G025082P04LogH3 q11EdgeS004G025082P04LogH4_exact hBridge32
theorem q11EdgeS004G025082P04LogH2_exact : hsum (q11EdgeS004G025082P04LogY ^ 2) 2 4 = q11EdgeS004G025082P04LogH2 := by
  have hBridge1 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt2 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge6 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge8 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogH2 = N3.frac (202640362959866843632710176809765981275361803835984483409152139863218509216) (1010475661979398415131820148495909287274142784825639921678741804307817465455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P04LogH3 = N3.frac (36928480121503763100569328433078113869823920852575) (257742083065921020913009109989285244798646649161093) := rfl
  have hInt19 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257742083065921020913009109989285244798646649161093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202095132395879683026364029699181857454828556965127984335748360861563493091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20670300729152825295601 : Int) * (36928480121503763100569328433078113869823920852575 : Int) * (202095132395879683026364029699181857454828556965127984335748360861563493091 : Int) = (109046112797432121269229422116824764106649374171299814680755800331003225 : Int) * 5488688187599298064122609 * 257742083065921020913009109989285244798646649161093 := rfl
  have hBridge23 : ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH3) = N3.frac (109046112797432121269229422116824764106649374171299814680755800331003225) (202095132395879683026364029699181857454828556965127984335748360861563493091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202095132395879683026364029699181857454828556965127984335748360861563493091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1010475661979398415131820148495909287274142784825639921678741804307817465455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202095132395879683026364029699181857454828556965127984335748360861563493091 + (109046112797432121269229422116824764106649374171299814680755800331003225 : Int) * 5) * (1010475661979398415131820148495909287274142784825639921678741804307817465455 : Int) = (202640362959866843632710176809765981275361803835984483409152139863218509216 : Int) * 5 * 202095132395879683026364029699181857454828556965127984335748360861563493091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH3)) = N3.frac (202640362959866843632710176809765981275361803835984483409152139863218509216) (1010475661979398415131820148495909287274142784825639921678741804307817465455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1010475661979398415131820148495909287274142784825639921678741804307817465455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1010475661979398415131820148495909287274142784825639921678741804307817465455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202640362959866843632710176809765981275361803835984483409152139863218509216 : Int) * 1010475661979398415131820148495909287274142784825639921678741804307817465455 = (202640362959866843632710176809765981275361803835984483409152139863218509216 : Int) * 1010475661979398415131820148495909287274142784825639921678741804307817465455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH3)) = q11EdgeS004G025082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 2 3 q11EdgeS004G025082P04LogH3 q11EdgeS004G025082P04LogH2 q11EdgeS004G025082P04LogH3_exact hBridge32
theorem q11EdgeS004G025082P04LogH1_exact : hsum (q11EdgeS004G025082P04LogY ^ 2) 1 5 = q11EdgeS004G025082P04LogH1 := by
  have hBridge1 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt2 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge6 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge8 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogH1 = N3.frac (1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181) (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P04LogH2 = N3.frac (202640362959866843632710176809765981275361803835984483409152139863218509216) (1010475661979398415131820148495909287274142784825639921678741804307817465455) := rfl
  have hInt19 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1010475661979398415131820148495909287274142784825639921678741804307817465455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20670300729152825295601 : Int) * (202640362959866843632710176809765981275361803835984483409152139863218509216 : Int) * (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) = (4188637242245128789054173757634392434519224904801746062494344786284448467337156082842189742758816 : Int) * 5488688187599298064122609 * 1010475661979398415131820148495909287274142784825639921678741804307817465455 := rfl
  have hBridge23 : ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH2) = N3.frac (4188637242245128789054173757634392434519224904801746062494344786284448467337156082842189742758816) (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 + (4188637242245128789054173757634392434519224904801746062494344786284448467337156082842189742758816 : Int) * 3) * (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) = (1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181 : Int) * 3 * 5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH2)) = N3.frac (1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181) (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181 : Int) * 5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 = (1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181 : Int) * 5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH2)) = q11EdgeS004G025082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 1 4 q11EdgeS004G025082P04LogH2 q11EdgeS004G025082P04LogH1 q11EdgeS004G025082P04LogH2_exact hBridge32
theorem q11EdgeS004G025082P04LogH0_exact : hsum (q11EdgeS004G025082P04LogY ^ 2) 0 6 = q11EdgeS004G025082P04LogH0 := by
  have hBridge1 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt2 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge6 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge8 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P04LogH0 = N3.frac (30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636) (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P04LogH1 = N3.frac (1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181) (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095) := rfl
  have hInt19 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20670300729152825295601 : Int) * (1852917247163213537644990368881262160086474297569375493676722780004701752743933756443490713323416181 : Int) * (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) = (38300356725097618595187822652668012736596641297373216413268626415488203728357660713674529028101778305610645375976471519781 : Int) * 5488688187599298064122609 * 5546185829762905226567808585370883302955865217993721242842685305655251912829789801081945570741972095 := rfl
  have hBridge23 : ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH1) = N3.frac (38300356725097618595187822652668012736596641297373216413268626415488203728357660713674529028101778305610645375976471519781) (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 + (38300356725097618595187822652668012736596641297373216413268626415488203728357660713674529028101778305610645375976471519781 : Int) * 1) * (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) = (30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636 : Int) * 1 * 30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH1)) = N3.frac (30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636) (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636 : Int) * 30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 = (30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636 : Int) * 30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P04LogY ^ 2) * q11EdgeS004G025082P04LogH1)) = q11EdgeS004G025082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 0 5 q11EdgeS004G025082P04LogH1 q11EdgeS004G025082P04LogH0 q11EdgeS004G025082P04LogH1_exact hBridge32
theorem q11EdgeS004G025082P04LogP0_exact : (q11EdgeS004G025082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P04LogP0 := by
  have hBridge1 : q11EdgeS004G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P04LogP1_exact : (q11EdgeS004G025082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P04LogP1 := by
  have hBridge1 : q11EdgeS004G025082P04LogP1 = N3.frac (20670300729152825295601) (5488688187599298064122609) := rfl
  have hBridge2 : q11EdgeS004G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt4 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge8 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge10 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20670300729152825295601 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 1 * 5488688187599298064122609 := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogP0 * (q11EdgeS004G025082P04LogY ^ 2)) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20670300729152825295601 : Int) * 5488688187599298064122609 = (20670300729152825295601 : Int) * 5488688187599298064122609 := rfl
  have hBridge19 : (q11EdgeS004G025082P04LogP0 * (q11EdgeS004G025082P04LogY ^ 2)) = q11EdgeS004G025082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 0 q11EdgeS004G025082P04LogP0 q11EdgeS004G025082P04LogP1 q11EdgeS004G025082P04LogP0_exact hBridge19
theorem q11EdgeS004G025082P04LogP2_exact : (q11EdgeS004G025082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P04LogP2 := by
  have hBridge1 : q11EdgeS004G025082P04LogP2 = N3.frac (427261332233615821079165337157233533029951201) (30125698020692067379442623245500872768672984966881) := rfl
  have hBridge2 : q11EdgeS004G025082P04LogP1 = N3.frac (20670300729152825295601) (5488688187599298064122609) := rfl
  have hBridge3 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt4 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge8 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge10 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge9.trans hBridge8
  have hInt11 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30125698020692067379442623245500872768672984966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20670300729152825295601 : Int) * (20670300729152825295601 : Int) * (30125698020692067379442623245500872768672984966881 : Int) = (427261332233615821079165337157233533029951201 : Int) * 5488688187599298064122609 * 5488688187599298064122609 := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogP1 * (q11EdgeS004G025082P04LogY ^ 2)) = N3.frac (427261332233615821079165337157233533029951201) (30125698020692067379442623245500872768672984966881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30125698020692067379442623245500872768672984966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30125698020692067379442623245500872768672984966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427261332233615821079165337157233533029951201 : Int) * 30125698020692067379442623245500872768672984966881 = (427261332233615821079165337157233533029951201 : Int) * 30125698020692067379442623245500872768672984966881 := rfl
  have hBridge19 : (q11EdgeS004G025082P04LogP1 * (q11EdgeS004G025082P04LogY ^ 2)) = q11EdgeS004G025082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 1 q11EdgeS004G025082P04LogP1 q11EdgeS004G025082P04LogP2 q11EdgeS004G025082P04LogP1_exact hBridge19
theorem q11EdgeS004G025082P04LogP3_exact : (q11EdgeS004G025082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P04LogP3 := by
  have hBridge1 : q11EdgeS004G025082P04LogP3 = N3.frac (8831620227207316644156084242798188854885652932565417418479429966801) (165350562869356104294297842481148792463041546607831987183794113432188312529) := rfl
  have hBridge2 : q11EdgeS004G025082P04LogP2 = N3.frac (427261332233615821079165337157233533029951201) (30125698020692067379442623245500872768672984966881) := rfl
  have hBridge3 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt4 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge8 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge10 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge9.trans hBridge8
  have hInt11 : (30125698020692067379442623245500872768672984966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165350562869356104294297842481148792463041546607831987183794113432188312529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427261332233615821079165337157233533029951201 : Int) * (20670300729152825295601 : Int) * (165350562869356104294297842481148792463041546607831987183794113432188312529 : Int) = (8831620227207316644156084242798188854885652932565417418479429966801 : Int) * 30125698020692067379442623245500872768672984966881 * 5488688187599298064122609 := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogP2 * (q11EdgeS004G025082P04LogY ^ 2)) = N3.frac (8831620227207316644156084242798188854885652932565417418479429966801) (165350562869356104294297842481148792463041546607831987183794113432188312529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165350562869356104294297842481148792463041546607831987183794113432188312529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165350562869356104294297842481148792463041546607831987183794113432188312529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8831620227207316644156084242798188854885652932565417418479429966801 : Int) * 165350562869356104294297842481148792463041546607831987183794113432188312529 = (8831620227207316644156084242798188854885652932565417418479429966801 : Int) * 165350562869356104294297842481148792463041546607831987183794113432188312529 := rfl
  have hBridge19 : (q11EdgeS004G025082P04LogP2 * (q11EdgeS004G025082P04LogY ^ 2)) = q11EdgeS004G025082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 2 q11EdgeS004G025082P04LogP2 q11EdgeS004G025082P04LogP3 q11EdgeS004G025082P04LogP2_exact hBridge19
theorem q11EdgeS004G025082P04LogP4_exact : (q11EdgeS004G025082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P04LogP4 := by
  have hBridge1 : q11EdgeS004G025082P04LogP4 = N3.frac (182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401) (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161) := rfl
  have hBridge2 : q11EdgeS004G025082P04LogP3 = N3.frac (8831620227207316644156084242798188854885652932565417418479429966801) (165350562869356104294297842481148792463041546607831987183794113432188312529) := rfl
  have hBridge3 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt4 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge8 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge10 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge9.trans hBridge8
  have hInt11 : (165350562869356104294297842481148792463041546607831987183794113432188312529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8831620227207316644156084242798188854885652932565417418479429966801 : Int) * (20670300729152825295601 : Int) * (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 : Int) = (182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401 : Int) * 165350562869356104294297842481148792463041546607831987183794113432188312529 * 5488688187599298064122609 := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogP3 * (q11EdgeS004G025082P04LogY ^ 2)) = N3.frac (182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401) (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401 : Int) * 907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 = (182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401 : Int) * 907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 := rfl
  have hBridge19 : (q11EdgeS004G025082P04LogP3 * (q11EdgeS004G025082P04LogY ^ 2)) = q11EdgeS004G025082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 3 q11EdgeS004G025082P04LogP3 q11EdgeS004G025082P04LogP4 q11EdgeS004G025082P04LogP3_exact hBridge19
theorem q11EdgeS004G025082P04LogP5_exact : (q11EdgeS004G025082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P04LogP5 := by
  have hBridge1 : q11EdgeS004G025082P04LogP5 = N3.frac (3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001) (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049) := rfl
  have hBridge2 : q11EdgeS004G025082P04LogP4 = N3.frac (182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401) (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161) := rfl
  have hBridge3 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt4 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge8 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge10 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge9.trans hBridge8
  have hInt11 : (907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182552246022044237835692070662549976990610878490783259107857861750520229302543340441342401 : Int) * (20670300729152825295601 : Int) * (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 : Int) = (3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001 : Int) * 907557681233929946165641404878871813210959762944427112465166686379950313008511058358863820666868161 * 5488688187599298064122609 := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogP4 * (q11EdgeS004G025082P04LogY ^ 2)) = N3.frac (3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001) (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001 : Int) * 4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 = (3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001 : Int) * 4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 := rfl
  have hBridge19 : (q11EdgeS004G025082P04LogP4 * (q11EdgeS004G025082P04LogY ^ 2)) = q11EdgeS004G025082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 4 q11EdgeS004G025082P04LogP4 q11EdgeS004G025082P04LogP5 q11EdgeS004G025082P04LogP4_exact hBridge19
theorem q11EdgeS004G025082P04LogP6_exact : (q11EdgeS004G025082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P04LogP6 := by
  have hBridge1 : q11EdgeS004G025082P04LogP6 = N3.frac (77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601) (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841) := rfl
  have hBridge2 : q11EdgeS004G025082P04LogP5 = N3.frac (3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001) (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049) := rfl
  have hBridge3 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hInt4 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge8 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge10 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge9.trans hBridge8
  have hInt11 : (4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3773409824057946960366300577445164691555373247977393476425070493697340065145523816837466501192972459234080078001 : Int) * (20670300729152825295601 : Int) * (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 : Int) = (77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601 : Int) * 4981301124553680440548000011823851921089836548977688833330557514183905003073808089725717479960644374886733319018684342352049 * 5488688187599298064122609 := rfl
  have hBridge15 : (q11EdgeS004G025082P04LogP5 * (q11EdgeS004G025082P04LogY ^ 2)) = N3.frac (77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601) (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601 : Int) * 27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 = (77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601 : Int) * 27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 := rfl
  have hBridge19 : (q11EdgeS004G025082P04LogP5 * (q11EdgeS004G025082P04LogY ^ 2)) = q11EdgeS004G025082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04LogY ^ 2) 5 q11EdgeS004G025082P04LogP5 q11EdgeS004G025082P04LogP6 q11EdgeS004G025082P04LogP5_exact hBridge19
def q11EdgeS004G025082P04LogPositive : QI := ⟨((448620973249 : Rat) / 549755813888), ((224310486625 : Rat) / 274877906944)⟩
theorem q11EdgeS004G025082P04LogPositive_exact : logPos q11EdgeS004G025082P04LogArgument q11EdgeS004G025082P04LogK = q11EdgeS004G025082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P04LogArgument q11EdgeS004G025082P04LogK q11EdgeS004G025082P04LogDown q11EdgeS004G025082P04LogUp q11EdgeS004G025082P04LogY q11EdgeS004G025082P04LogH0 q11EdgeS004G025082P04LogP6 q11EdgeS004G025082P04LogPositive
    q11EdgeS004G025082P04LogDown_exact q11EdgeS004G025082P04LogUp_exact q11EdgeS004G025082P04LogY_exact q11EdgeS004G025082P04LogH0_exact q11EdgeS004G025082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P04LogDown = N3.frac (1243283324327) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P04LogUp = N3.frac (155410415541) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G025082P04LogY = N3.frac (143771696551) (2342794952103) := rfl
  have hBridge7 : q11EdgeS004G025082P04LogH0 = N3.frac (30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636) (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855) := rfl
  have hBridge8 : q11EdgeS004G025082P04LogP6 = N3.frac (77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601) (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1243283324327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1243283324326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2342794952103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2342794952102 rfl
  have hInt15 : (0 : Int) * 2342794952103 ≤ (143771696551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143771696551 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G025082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143771696551 : Int) * (30479585006775366977499632339353985308285597773938804975655564546428241000290518209037503573232039624835647594934603008115636 : Int) * (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 : Int) = (4382101646594517340110743185407667431115349149198370965003520768263675015990465086792279949509295007252678609266510708372453009310371436 : Int) * 2342794952103 * 30441284650050269358904444516701317295549001132641431759242295920012752796562160548323829044203937846530036949558626536595855 := rfl
  have hBridge21 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0) = N3.frac (4382101646594517340110743185407667431115349149198370965003520768263675015990465086792279949509295007252678609266510708372453009310371436) (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4382101646594517340110743185407667431115349149198370965003520768263675015990465086792279949509295007252678609266510708372453009310371436 : Int) * (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 : Int) = (8764203293189034680221486370815334862230698298396741930007041536527350031980930173584559899018590014505357218533021416744906018620742872 : Int) * 1 * 71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) = N3.frac (8764203293189034680221486370815334862230698298396741930007041536527350031980930173584559899018590014505357218533021416744906018620742872) (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (64053908471047630836151879984458352102750483436443970243011483970147808933804229230689457683629957879051703787578345864638278231136146697628869311317105127343623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143771696551 : Int) * (77997515837617415264888250078569067998368966078889292056351011573148668676864987445145631568512349592799879453174747372702807962173601 : Int) * (64053908471047630836151879984458352102750483436443970243011483970147808933804229230689457683629957879051703787578345864638278231136146697628869311317105127343623 : Int) = (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151 : Int) * 2342794952103 * 27340808641212885602165559373048922075416203330916218100134916760668311576358302285741203248161435318173366095679759325682234533255421040664578375841 := rfl
  have hBridge31 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) = N3.frac (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151) (64053908471047630836151879984458352102750483436443970243011483970147808933804229230689457683629957879051703787578345864638278231136146697628869311317105127343623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2342794952103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (143771696551 : Int) * (143771696551 : Int) * (5488688187599298064122609 : Int) = (20670300729152825295601 : Int) * 2342794952103 * 2342794952103 := rfl
  have hBridge36 : (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) = N3.frac (20670300729152825295601) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G025082P04LogY ^ 2) = (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogY) := pow_two q11EdgeS004G025082P04LogY
  have hBridge38 : (q11EdgeS004G025082P04LogY ^ 2) = N3.frac (20670300729152825295601) (5488688187599298064122609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5488688187599298064122609 - (20670300729152825295601 : Int) * 1) * (5488688187599298064122609 : Int) = (5468017886870145238827008 : Int) * 1 * 5488688187599298064122609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2)) = N3.frac (5468017886870145238827008) (5488688187599298064122609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (64053908471047630836151879984458352102750483436443970243011483970147808933804229230689457683629957879051703787578345864638278231136146697628869311317105127343623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5488688187599298064122609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (63812682606921198182021687229584541357202545721898808442473276864042400485473633822777259842843095444272279635017724839624482006349566477504435570280436519141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5468017886870145238827008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151 : Int) * 5488688187599298064122609 * (63812682606921198182021687229584541357202545721898808442473276864042400485473633822777259842843095444272279635017724839624482006349566477504435570280436519141376 : Int) = (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151 : Int) * 64053908471047630836151879984458352102750483436443970243011483970147808933804229230689457683629957879051703787578345864638278231136146697628869311317105127343623 * (5468017886870145238827008 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))) = N3.frac (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151) (63812682606921198182021687229584541357202545721898808442473276864042400485473633822777259842843095444272279635017724839624482006349566477504435570280436519141376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (63812682606921198182021687229584541357202545721898808442473276864042400485473633822777259842843095444272279635017724839624482006349566477504435570280436519141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151 : Int) * (31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 : Int) = (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151 : Int) * 1 * 63812682606921198182021687229584541357202545721898808442473276864042400485473633822777259842843095444272279635017724839624482006349566477504435570280436519141376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2)))) = N3.frac (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151) (31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G025082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G025082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G025082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((155410415541 : Int) * 1099511627776 - (1243283324327 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G025082P04LogUp - q11EdgeS004G025082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1243283324327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1243283324327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1243283324327 : Int) = (1 : Int) * 1099511627776 * (1243283324327 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G025082P04LogUp - q11EdgeS004G025082P04LogDown) / q11EdgeS004G025082P04LogDown) = N3.frac (1) (1243283324327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8764203293189034680221486370815334862230698298396741930007041536527350031980930173584559899018590014505357218533021416744906018620742872 : Int) * 31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 - (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151 : Int) * 71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065) * (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) = (19604790151905164858271933794682754970420602468277257204251902093414953754221869937259019059045412745915686761703981444038546563443844567093547833782058757693917 : Int) * 71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 * 31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) = N3.frac (19604790151905164858271933794682754970420602468277257204251902093414953754221869937259019059045412745915686761703981444038546563443844567093547833782058757693917) (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G025082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19604790151905164858271933794682754970420602468277257204251902093414953754221869937259019059045412745915686761703981444038546563443844567093547833782058757693917 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440) * (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 : Int) = (12415289185933150113215336137216127143831413214179262825191026412754184164289369012060224999547593401195201482150712609492070281658739853877045880902870137901317470524817520973 : Int) * 159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) + ((q11EdgeS004G025082P04LogK : Rat) * L2.lo)) = N3.frac (12415289185933150113215336137216127143831413214179262825191026412754184164289369012060224999547593401195201482150712609492070281658739853877045880902870137901317470524817520973) (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8764203293189034680221486370815334862230698298396741930007041536527350031980930173584559899018590014505357218533021416744906018620742872 : Int) * 31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 + (11213835178737747618296468775221433952556387954029683624648912428236619532619871648959902499871403692152052683211219592844312607043249649354950151 : Int) * 71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065) * (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) = (19604790151905276996623721172158937935108354682616782768131442390251200243346152303454345257761902344940685475740902964565378675639773010219618266278552307195427 : Int) * 71317688013668309919236786608059083636982727603636175868267397697498029507171026224872521282549324836925326879992022683794550891393333065 * 31906341303460599091010843614792270678601272860949404221236638432021200242736816911388629921421547722136139817508862419812241003174783238752217785140218259570688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) = N3.frac (19604790151905276996623721172158937935108354682616782768131442390251200243346152303454345257761902344940685475740902964565378675639773010219618266278552307195427) (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1243283324327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((19604790151905276996623721172158937935108354682616782768131442390251200243346152303454345257761902344940685475740902964565378675639773010219618266278552307195427 : Int) * 1243283324327 + (1 : Int) * 159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440) * (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) = (19604790152033591841193569228192796476390365483876262085568903076649125055943401124507770502668085205093634767080924413143383811349333549325544229704506936090147 : Int) * 159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 * 1243283324327 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) + ((q11EdgeS004G025082P04LogUp - q11EdgeS004G025082P04LogDown) / q11EdgeS004G025082P04LogDown)) = N3.frac (19604790152033591841193569228192796476390365483876262085568903076649125055943401124507770502668085205093634767080924413143383811349333549325544229704506936090147) (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G025082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19604790152033591841193569228192796476390365483876262085568903076649125055943401124507770502668085205093634767080924413143383811349333549325544229704506936090147 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440) * (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 : Int) = (12415289185945397864745141047878524957764291444624453849466806837591193434273396338587711557015660240769528107496329017622288591728113298847277661998214881114016510835267225267 : Int) * 159531706517302995455054218073961353393006364304747021106183192160106001213684084556943149607107738610680699087544312099061205015873916193761088925701091297853440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) + ((q11EdgeS004G025082P04LogUp - q11EdgeS004G025082P04LogDown) / q11EdgeS004G025082P04LogDown)) + ((q11EdgeS004G025082P04LogK : Rat) * L2.hi)) = N3.frac (12415289185945397864745141047878524957764291444624453849466806837591193434273396338587711557015660240769528107496329017622288591728113298847277661998214881114016510835267225267) (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (897241946498 : Int) * 15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 ≤ (12415289185933150113215336137216127143831413214179262825191026412754184164289369012060224999547593401195201482150712609492070281658739853877045880902870137901317470524817520973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1814417554035291541010214441028930772121064170611933481408701709538514986105128815506593548671195764851028539878358679785116250139462715813827900079989559689013490388249346048 rfl
  have hInt114 : (12415289185933150113215336137216127143831413214179262825191026412754184164289369012060224999547593401195201482150712609492070281658739853877045880902870137901317470524817520973 : Int) * 1099511627776 < ((897241946498 : Int)+1) * 15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13399711561765851671790213765792639947884578177176593159119327938298742514894711401792214511699033823722493940852109316722643322449831354788692940154870984310986509611750653951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) + ((q11EdgeS004G025082P04LogK : Rat) * L2.lo))) = N3.frac (897241946498) 1099511627776 := root129_rdn_cert (897241946498 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((897241946500 : Int)-1) * 15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 < (12415289185945397864745141047878524957764291444624453849466806837591193434273396338587711557015660240769528107496329017622288591728113298847277661998214881114016510835267225267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66833659365939830341065026810275613701846075551473286177553989440600795407499005880525408636688949133101548498585361894044641198474141361509925524578621824608241262046216191 rfl
  have hInt118 : (12415289185945397864745141047878524957764291444624453849466806837591193434273396338587711557015660240769528107496329017622288591728113298847277661998214881114016510835267225267 : Int) * 1099511627776 ≤ (897241946500 : Int) * 15214129115801143212800428206821570720005642347788526640528029647837257500999840217298808060370229588573522480730467996507759572589294070602520840234860544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15147295456435203382459363180011295106303796272237053354350475658396656705592341211418282651733540639440420932231882634613714931390819929241010914710281922175391758737953783808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) + ((q11EdgeS004G025082P04LogUp - q11EdgeS004G025082P04LogDown) / q11EdgeS004G025082P04LogDown)) + ((q11EdgeS004G025082P04LogK : Rat) * L2.hi))) = N3.frac (897241946500) 1099511627776 := root129_rup_cert (897241946500 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G025082P04LogPositive.lo = N3.frac (448620973249) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G025082P04LogPositive.hi = N3.frac (224310486625) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (897241946498 : Int) * 549755813888 = (448620973249 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) + ((q11EdgeS004G025082P04LogK : Rat) * L2.lo))) = q11EdgeS004G025082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (897241946500 : Int) * 274877906944 = (224310486625 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P04LogY * q11EdgeS004G025082P04LogP6) / ((1 : Rat) - (q11EdgeS004G025082P04LogY ^ 2))))) + ((q11EdgeS004G025082P04LogUp - q11EdgeS004G025082P04LogDown) / q11EdgeS004G025082P04LogDown)) + ((q11EdgeS004G025082P04LogK : Rat) * L2.hi))) = q11EdgeS004G025082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G025082P04LogValue : QI := ⟨((448620973249 : Rat) / 549755813888), ((224310486625 : Rat) / 274877906944)⟩
theorem q11EdgeS004G025082P04LogValue_exact : logI q11EdgeS004G025082P04LogArgument = q11EdgeS004G025082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P04LogArgument q11EdgeS004G025082P04LogK q11EdgeS004G025082P04LogPositive q11EdgeS004G025082P04LogValue q11EdgeS004G025082P04LogK_exact q11EdgeS004G025082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P04LogArgument = N3.frac (80070224085282880389390612694866333530310281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (80070224085282880389390612694866333530310281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80070224085282880389390612694866333530310280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P04LogPositive.lo = N3.frac (448620973249) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G025082P04LogPositive.hi = N3.frac (224310486625) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G025082P04LogValue.lo = N3.frac (448620973249) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G025082P04LogValue.hi = N3.frac (224310486625) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (448620973249 : Int) * 549755813888 = (448620973249 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G025082P04LogPositive.lo = q11EdgeS004G025082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (224310486625 : Int) * 274877906944 = (224310486625 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G025082P04LogPositive.hi = q11EdgeS004G025082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P04AtanMagnitude : Rat := ((7426582852466337182659 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082P04AtanReduced : Rat := ((4991602069550000000000 : Rat) / 7426582852466337182659)
def q11EdgeS004G025082P04AtanRatio : Rat := ((-2313340279199011547977 : Rat) / 44681137618515348730636)
def q11EdgeS004G025082P04AtanDown : Rat := ((-3557911503 : Rat) / 68719476736)
def q11EdgeS004G025082P04AtanUp : Rat := ((-56926584047 : Rat) / 1099511627776)
def q11EdgeS004G025082P04AtanIndex : Nat := 3
theorem q11EdgeS004G025082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P04AtanArgument = q11EdgeS004G025082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P04AtanArgument = N3.frac (7426582852466337182659) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (7426582852466337182659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7426582852466337182659 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P04AtanMagnitude = N3.frac (7426582852466337182659) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7426582852466337182659 : Int) * 4991602069550000000000 = (7426582852466337182659 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P04AtanArgument = q11EdgeS004G025082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P04AtanMagnitude = q11EdgeS004G025082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P04AtanMagnitude = N3.frac (7426582852466337182659) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (7426582852466337182659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2434980782916337182658 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (7426582852466337182659 : Int) = (4991602069550000000000 : Int) * 1 * (7426582852466337182659 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P04AtanMagnitude) = N3.frac (4991602069550000000000) (7426582852466337182659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P04AtanReduced = N3.frac (4991602069550000000000) (7426582852466337182659) := rfl
  have hInt14 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 7426582852466337182659 = (4991602069550000000000 : Int) * 7426582852466337182659 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P04AtanMagnitude) = q11EdgeS004G025082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P04AtanIndex_exact : atIdx q11EdgeS004G025082P04AtanReduced = q11EdgeS004G025082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P04AtanReduced = N3.frac (4991602069550000000000) (7426582852466337182659) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7426582852466337182659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7426582852466337182658 rfl
  have hInt12 : (1 : Int) * 7426582852466337182659 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32506233703933662817341 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7426582852466337182659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7426582852466337182658 rfl
  have hInt24 : (3 : Int) * 7426582852466337182659 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17653067999000988452023 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7426582852466337182659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7426582852466337182658 rfl
  have hInt36 : (5 : Int) * 7426582852466337182659 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2799902294068314086705 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G025082P04AtanIndex]
theorem q11EdgeS004G025082P04AtanRatio_exact : (q11EdgeS004G025082P04AtanReduced - (q11EdgeS004G025082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P04AtanReduced * ((q11EdgeS004G025082P04AtanIndex : Rat) / 4)) = q11EdgeS004G025082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P04AtanReduced = N3.frac (4991602069550000000000) (7426582852466337182659) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G025082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G025082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29706331409865348730636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 4 - (3 : Int) * 7426582852466337182659) * (29706331409865348730636 : Int) = (-2313340279199011547977 : Int) * 7426582852466337182659 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082P04AtanReduced - ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2313340279199011547977) (29706331409865348730636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (3 : Int) * (7426582852466337182659 : Int) = (3743701552162500000000 : Int) * 7426582852466337182659 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082P04AtanReduced * ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3743701552162500000000) (7426582852466337182659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7426582852466337182659 + (3743701552162500000000 : Int) * 1) * (7426582852466337182659 : Int) = (11170284404628837182659 : Int) * 1 * 7426582852466337182659 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P04AtanReduced * ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11170284404628837182659) (7426582852466337182659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29706331409865348730636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7426582852466337182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44681137618515348730636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11170284404628837182659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2313340279199011547977 : Int) * 7426582852466337182659 * (44681137618515348730636 : Int) = (-2313340279199011547977 : Int) * 29706331409865348730636 * (11170284404628837182659 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P04AtanReduced - ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P04AtanReduced * ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2313340279199011547977) (44681137618515348730636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P04AtanRatio = N3.frac (-2313340279199011547977) (44681137618515348730636) := rfl
  have hInt35 : (44681137618515348730636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44681137618515348730636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2313340279199011547977 : Int) * 44681137618515348730636 = (-2313340279199011547977 : Int) * 44681137618515348730636 := rfl
  have hBridge38 : ((q11EdgeS004G025082P04AtanReduced - ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P04AtanReduced * ((q11EdgeS004G025082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P04AtanDown_exact : rdn q11EdgeS004G025082P04AtanRatio = q11EdgeS004G025082P04AtanDown := by
  have hBridge1 : q11EdgeS004G025082P04AtanRatio = N3.frac (-2313340279199011547977) (44681137618515348730636) := rfl
  have hInt2 : 0 < (44681137618515348730636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-56926584048 : Int) * 44681137618515348730636 ≤ (-2313340279199011547977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18777059926167576685376 rfl
  have hInt4 : (-2313340279199011547977 : Int) * 1099511627776 < ((-56926584048 : Int)+1) * 44681137618515348730636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25904077692347772045259 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P04AtanRatio) = N3.frac (-56926584048) 1099511627776 := root129_rdn_cert (-56926584048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56926584048 : Int) * 68719476736 = (-3557911503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P04AtanRatio) = q11EdgeS004G025082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P04AtanUp_exact : rup q11EdgeS004G025082P04AtanRatio = q11EdgeS004G025082P04AtanUp := by
  have hBridge1 : q11EdgeS004G025082P04AtanRatio = N3.frac (-2313340279199011547977) (44681137618515348730636) := rfl
  have hInt2 : 0 < (44681137618515348730636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-56926584047 : Int)-1) * 44681137618515348730636 < (-2313340279199011547977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18777059926167576685375 rfl
  have hInt4 : (-2313340279199011547977 : Int) * 1099511627776 ≤ (-56926584047 : Int) * 44681137618515348730636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25904077692347772045260 rfl
  have hBridge5 : (rup q11EdgeS004G025082P04AtanRatio) = N3.frac (-56926584047) 1099511627776 := root129_rup_cert (-56926584047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P04AtanUp = N3.frac (-56926584047) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56926584047 : Int) * 1099511627776 = (-56926584047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P04AtanRatio) = q11EdgeS004G025082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P04AtanH0 : Rat := ((903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717 : Rat) / (385 * 2 ^ 360))
def q11EdgeS004G025082P04AtanH1 : Rat := ((191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS004G025082P04AtanH2 : Rat := ((8093552302254214658279105289592755051454828960967864339181461060477 : Rat) / (385 * 2 ^ 216))
def q11EdgeS004G025082P04AtanH3 : Rat := ((244797874772620042056184763413559270164852551 : Rat) / (77 * 2 ^ 144))
def q11EdgeS004G025082P04AtanH4 : Rat := ((51832102703197479879575 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G025082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P04AtanP1 : Rat := ((12658734263179719009 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G025082P04AtanP2 : Rat := ((160243553145800183522913709656195942081 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G025082P04AtanP3 : Rat := ((2028480556660401030283197863512077702954243486723618717729 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G025082P04AtanP4 : Rat := ((25677996324790887892785193010753810842086526210938790885242891261571106610561 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G025082P04AtanP5 : Rat := ((325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G025082P04AtanP6 : Rat := ((4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G025082P04AtanH6_exact : hsum (-q11EdgeS004G025082P04AtanDown ^ 2) 6 0 = q11EdgeS004G025082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge8 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (-12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P04AtanH5_exact : hsum (-q11EdgeS004G025082P04AtanDown ^ 2) 5 1 = q11EdgeS004G025082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge8 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (-12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12658734263179719009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH6)) = q11EdgeS004G025082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P04AtanDown ^ 2) 5 0 q11EdgeS004G025082P04AtanH6 q11EdgeS004G025082P04AtanH5 q11EdgeS004G025082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1cd00b29b6716416 : q11EdgeS004G025082P04AtanH4 = N3.frac (51832102703197479879575) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanH4_exact : hsum (-q11EdgeS004G025082P04AtanDown ^ 2) 4 2 = q11EdgeS004G025082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge8 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (-12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P04AtanH4 = N3.frac (51832102703197479879575) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1cd00b29b6716416
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12658734263179719009 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-12658734263179719009 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH5) = N3.frac (-12658734263179719009) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-12658734263179719009 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51832102703197479879575 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH5)) = N3.frac (51832102703197479879575) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51832102703197479879575 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51832102703197479879575 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH5)) = q11EdgeS004G025082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P04AtanDown ^ 2) 4 1 q11EdgeS004G025082P04AtanH5 q11EdgeS004G025082P04AtanH4 q11EdgeS004G025082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2d99d86539ac2fb5 : q11EdgeS004G025082P04AtanH3 = N3.frac (244797874772620042056184763413559270164852551) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanH3_exact : hsum (-q11EdgeS004G025082P04AtanDown ^ 2) 3 3 = q11EdgeS004G025082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge8 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (-12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P04AtanH3 = N3.frac (244797874772620042056184763413559270164852551) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2d99d86539ac2fb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P04AtanH4 = N3.frac (51832102703197479879575) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1cd00b29b6716416
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12658734263179719009 : Int) * (51832102703197479879575 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-72903201602401785815448226510386628704575 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH4) = N3.frac (-72903201602401785815448226510386628704575) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-72903201602401785815448226510386628704575 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244797874772620042056184763413559270164852551 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH4)) = N3.frac (244797874772620042056184763413559270164852551) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244797874772620042056184763413559270164852551 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244797874772620042056184763413559270164852551 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH4)) = q11EdgeS004G025082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P04AtanDown ^ 2) 3 2 q11EdgeS004G025082P04AtanH4 q11EdgeS004G025082P04AtanH3 q11EdgeS004G025082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e45448f1762df3b : q11EdgeS004G025082P04AtanH2 = N3.frac (8093552302254214658279105289592755051454828960967864339181461060477) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanH2_exact : hsum (-q11EdgeS004G025082P04AtanDown ^ 2) 2 4 = q11EdgeS004G025082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge8 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (-12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P04AtanH2 = N3.frac (8093552302254214658279105289592755051454828960967864339181461060477) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0e45448f1762df3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P04AtanH3 = N3.frac (244797874772620042056184763413559270164852551) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2d99d86539ac2fb5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12658734263179719009 : Int) * (244797874772620042056184763413559270164852551 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-3098831244937743492116568409973647420018676974883445480096841959 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH3) = N3.frac (-3098831244937743492116568409973647420018676974883445480096841959) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-3098831244937743492116568409973647420018676974883445480096841959 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8093552302254214658279105289592755051454828960967864339181461060477 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH3)) = N3.frac (8093552302254214658279105289592755051454828960967864339181461060477) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8093552302254214658279105289592755051454828960967864339181461060477 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8093552302254214658279105289592755051454828960967864339181461060477 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH3)) = q11EdgeS004G025082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P04AtanDown ^ 2) 2 3 q11EdgeS004G025082P04AtanH3 q11EdgeS004G025082P04AtanH2 q11EdgeS004G025082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b89bfd8b0671f7f : q11EdgeS004G025082P04AtanH1 = N3.frac (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanH1_exact : hsum (-q11EdgeS004G025082P04AtanDown ^ 2) 1 5 = q11EdgeS004G025082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge8 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (-12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P04AtanH1 = N3.frac (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b89bfd8b0671f7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P04AtanH2 = N3.frac (8093552302254214658279105289592755051454828960967864339181461060477) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0e45448f1762df3b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12658734263179719009 : Int) * (8093552302254214658279105289592755051454828960967864339181461060477 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-102454127839382524429965342670811540134469839316435799821461858760544647076412015507293 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH2) = N3.frac (-102454127839382524429965342670811540134469839316435799821461858760544647076412015507293) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-102454127839382524429965342670811540134469839316435799821461858760544647076412015507293 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH2)) = N3.frac (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH2)) = q11EdgeS004G025082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P04AtanDown ^ 2) 1 4 q11EdgeS004G025082P04AtanH2 q11EdgeS004G025082P04AtanH1 q11EdgeS004G025082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1436debb4ff6339c : q11EdgeS004G025082P04AtanH0 = N3.frac (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanH0_exact : hsum (-q11EdgeS004G025082P04AtanDown ^ 2) 0 6 = q11EdgeS004G025082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge8 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (-12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P04AtanH0 = N3.frac (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1436debb4ff6339c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P04AtanH1 = N3.frac (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b89bfd8b0671f7f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12658734263179719009 : Int) * (191162083634249709656532269508513588818272208539029563815114245527584772408596113533704681 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-806623339307234606718689826023526948942515688646382691549069142716662153851250958526169629101237998789327043 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH1) = N3.frac (-806623339307234606718689826023526948942515688646382691549069142716662153851250958526169629101237998789327043) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-806623339307234606718689826023526948942515688646382691549069142716662153851250958526169629101237998789327043 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH1)) = N3.frac (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P04AtanDown ^ 2)) * q11EdgeS004G025082P04AtanH1)) = q11EdgeS004G025082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P04AtanDown ^ 2) 0 5 q11EdgeS004G025082P04AtanH1 q11EdgeS004G025082P04AtanH0 q11EdgeS004G025082P04AtanH1_exact hBridge33
theorem q11EdgeS004G025082P04AtanP0_exact : (q11EdgeS004G025082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fbd255d7f362de2a : q11EdgeS004G025082P04AtanP1 = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanP1_exact : (q11EdgeS004G025082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P04AtanP1 = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fbd255d7f362de2a
  have hBridge2 : q11EdgeS004G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge10 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12658734263179719009 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04AtanP0 * (q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12658734263179719009 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (12658734263179719009 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P04AtanP0 * (q11EdgeS004G025082P04AtanDown ^ 2)) = q11EdgeS004G025082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04AtanDown ^ 2) 0 q11EdgeS004G025082P04AtanP0 q11EdgeS004G025082P04AtanP1 q11EdgeS004G025082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef7bdec75aae0f4e : q11EdgeS004G025082P04AtanP2 = N3.frac (160243553145800183522913709656195942081) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanP2_exact : (q11EdgeS004G025082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P04AtanP2 = N3.frac (160243553145800183522913709656195942081) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ef7bdec75aae0f4e
  have hBridge2 : q11EdgeS004G025082P04AtanP1 = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fbd255d7f362de2a
  have hBridge3 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge10 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12658734263179719009 : Int) * (12658734263179719009 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (160243553145800183522913709656195942081 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04AtanP1 * (q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (160243553145800183522913709656195942081) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160243553145800183522913709656195942081 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (160243553145800183522913709656195942081 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P04AtanP1 * (q11EdgeS004G025082P04AtanDown ^ 2)) = q11EdgeS004G025082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04AtanDown ^ 2) 1 q11EdgeS004G025082P04AtanP1 q11EdgeS004G025082P04AtanP2 q11EdgeS004G025082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d568739576d17ce : q11EdgeS004G025082P04AtanP3 = N3.frac (2028480556660401030283197863512077702954243486723618717729) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanP3_exact : (q11EdgeS004G025082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P04AtanP3 = N3.frac (2028480556660401030283197863512077702954243486723618717729) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0d568739576d17ce
  have hBridge2 : q11EdgeS004G025082P04AtanP2 = N3.frac (160243553145800183522913709656195942081) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ef7bdec75aae0f4e
  have hBridge3 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge10 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160243553145800183522913709656195942081 : Int) * (12658734263179719009 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (2028480556660401030283197863512077702954243486723618717729 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04AtanP2 * (q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (2028480556660401030283197863512077702954243486723618717729) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2028480556660401030283197863512077702954243486723618717729 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (2028480556660401030283197863512077702954243486723618717729 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P04AtanP2 * (q11EdgeS004G025082P04AtanDown ^ 2)) = q11EdgeS004G025082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04AtanDown ^ 2) 2 q11EdgeS004G025082P04AtanP2 q11EdgeS004G025082P04AtanP3 q11EdgeS004G025082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_256620cd13999724 : q11EdgeS004G025082P04AtanP4 = N3.frac (25677996324790887892785193010753810842086526210938790885242891261571106610561) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanP4_exact : (q11EdgeS004G025082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P04AtanP4 = N3.frac (25677996324790887892785193010753810842086526210938790885242891261571106610561) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_256620cd13999724
  have hBridge2 : q11EdgeS004G025082P04AtanP3 = N3.frac (2028480556660401030283197863512077702954243486723618717729) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0d568739576d17ce
  have hBridge3 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge10 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2028480556660401030283197863512077702954243486723618717729 : Int) * (12658734263179719009 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (25677996324790887892785193010753810842086526210938790885242891261571106610561 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04AtanP3 * (q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (25677996324790887892785193010753810842086526210938790885242891261571106610561) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25677996324790887892785193010753810842086526210938790885242891261571106610561 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (25677996324790887892785193010753810842086526210938790885242891261571106610561 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P04AtanP3 * (q11EdgeS004G025082P04AtanDown ^ 2)) = q11EdgeS004G025082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04AtanDown ^ 2) 3 q11EdgeS004G025082P04AtanP3 q11EdgeS004G025082P04AtanP4 q11EdgeS004G025082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f433acff032bdbd : q11EdgeS004G025082P04AtanP5 = N3.frac (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanP5_exact : (q11EdgeS004G025082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P04AtanP5 = N3.frac (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0f433acff032bdbd
  have hBridge2 : q11EdgeS004G025082P04AtanP4 = N3.frac (25677996324790887892785193010753810842086526210938790885242891261571106610561) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_256620cd13999724
  have hBridge3 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge10 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25677996324790887892785193010753810842086526210938790885242891261571106610561 : Int) * (12658734263179719009 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04AtanP4 * (q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P04AtanP4 * (q11EdgeS004G025082P04AtanDown ^ 2)) = q11EdgeS004G025082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04AtanDown ^ 2) 4 q11EdgeS004G025082P04AtanP4 q11EdgeS004G025082P04AtanP5 q11EdgeS004G025082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cf6124f7464852c8 : q11EdgeS004G025082P04AtanP6 = N3.frac (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanP6_exact : (q11EdgeS004G025082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P04AtanP6 = N3.frac (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cf6124f7464852c8
  have hBridge2 : q11EdgeS004G025082P04AtanP5 = N3.frac (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0f433acff032bdbd
  have hBridge3 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3557911503 : Int) * (-3557911503 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12658734263179719009 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P04AtanDown ^ 2) = (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanDown) := pow_two q11EdgeS004G025082P04AtanDown
  have hBridge10 : (q11EdgeS004G025082P04AtanDown ^ 2) = N3.frac (12658734263179719009) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325050931886433312931188853768618845902307992984571683557698733147587547603758647414626371854049 : Int) * (12658734263179719009 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P04AtanP5 * (q11EdgeS004G025082P04AtanDown ^ 2)) = N3.frac (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P04AtanP5 * (q11EdgeS004G025082P04AtanDown ^ 2)) = q11EdgeS004G025082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P04AtanDown ^ 2) 5 q11EdgeS004G025082P04AtanP5 q11EdgeS004G025082P04AtanP6 q11EdgeS004G025082P04AtanP5_exact hBridge19
def q11EdgeS004G025082P04AtanSeries : QI := ⟨((-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103 : Rat) / (5005 * 2 ^ 468)), ((-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS004G025082P04AtanShifted : QI := ⟨((215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681 : Rat) / (477313995361328125 * 2 ^ 468)), ((215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G025082P04AtanPositive : QI := ⟨((356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681 : Rat) / (477313995361328125 * 2 ^ 468)), ((356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G025082P04AtanValue : QI := ⟨((67277979665 : Rat) / 68719476736), ((538223837321 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a0d064f501a6fbf6 : q11EdgeS004G025082P04AtanSeries.lo = N3.frac (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65a328f7251a9a09 : q11EdgeS004G025082P04AtanSeries.hi = N3.frac (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanSeries_exact : atser q11EdgeS004G025082P04AtanRatio = q11EdgeS004G025082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P04AtanRatio q11EdgeS004G025082P04AtanDown q11EdgeS004G025082P04AtanUp q11EdgeS004G025082P04AtanH0 q11EdgeS004G025082P04AtanP6 q11EdgeS004G025082P04AtanSeries
    q11EdgeS004G025082P04AtanDown_exact q11EdgeS004G025082P04AtanUp_exact q11EdgeS004G025082P04AtanH0_exact q11EdgeS004G025082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P04AtanDown = N3.frac (-3557911503) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G025082P04AtanUp = N3.frac (-56926584047) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P04AtanH0 = N3.frac (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1436debb4ff6339c
  have hBridge7 : q11EdgeS004G025082P04AtanP6 = N3.frac (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cf6124f7464852c8
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3557911503 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3557911502 rfl
  have hBridge11 : q11EdgeS004G025082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-3557911503 : Int) * (903382271028618558130731339937871228590695265641056767530757954897183812515272999774997944749034712668505638717 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (-3214154173698985610172603212167555349535577164391956542273680634037445468853485169084781599423949052349576037811576461651 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanH0) = N3.frac (-3214154173698985610172603212167555349535577164391956542273680634037445468853485169084781599423949052349576037811576461651) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082P04AtanDown) = N3.frac (3557911503) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3557911503) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3557911503 : Int) * (4114733368749290434619797600069092204802205435856847704343400865985511535285683022406155049520765975235762178917441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14639857184451041160421647312817616750233398560004207108602529003230012922732122016630665788691467900662331393342707421223823 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082P04AtanDown) * q11EdgeS004G025082P04AtanP6) = N3.frac (14639857184451041160421647312817616750233398560004207108602529003230012922732122016630665788691467900662331393342707421223823) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14639857184451041160421647312817616750233398560004207108602529003230012922732122016630665788691467900662331393342707421223823 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (14639857184451041160421647312817616750233398560004207108602529003230012922732122016630665788691467900662331393342707421223823 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082P04AtanDown) * q11EdgeS004G025082P04AtanP6) / (13 : Rat)) = N3.frac (14639857184451041160421647312817616750233398560004207108602529003230012922732122016630665788691467900662331393342707421223823) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-3214154173698985610172603212167555349535577164391956542273680634037445468853485169084781599423949052349576037811576461651 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (14639857184451041160421647312817616750233398560004207108602529003230012922732122016630665788691467900662331393342707421223823 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanH0) - (((-q11EdgeS004G025082P04AtanDown) * q11EdgeS004G025082P04AtanP6) / (13 : Rat))) = N3.frac (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-3214154173698985610172603212167555349535577164391956542273680634037445468853485169084781599423949052349576037811576461651 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (14639857184451041160421647312817616750233398560004207108602529003230012922732122016630665788691467900662331393342707421223823 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (-197319381228471696513185919724662698729082540935618959180651975857161317068391850532607471172243441892823462289817580003922785772500299600465393 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanH0) + (((-q11EdgeS004G025082P04AtanDown) * q11EdgeS004G025082P04AtanP6) / (13 : Rat))) = N3.frac (-197319381228471696513185919724662698729082540935618959180651975857161317068391850532607471172243441892823462289817580003922785772500299600465393) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-56926584047 : Int) * 68719476736 - (-3557911503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G025082P04AtanUp - q11EdgeS004G025082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-197319381228471696513185919724662698729082540935618959180651975857161317068391850532607471172243441892823462289817580003922785772500299600465393 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanH0) + (((-q11EdgeS004G025082P04AtanDown) * q11EdgeS004G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P04AtanUp - q11EdgeS004G025082P04AtanDown)) = N3.frac (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082P04AtanSeries.lo = N3.frac (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0d064f501a6fbf6
  have hBridge53 : q11EdgeS004G025082P04AtanSeries.hi = N3.frac (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65a328f7251a9a09
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanH0) - (((-q11EdgeS004G025082P04AtanDown) * q11EdgeS004G025082P04AtanP6) / (13 : Rat))) = q11EdgeS004G025082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082P04AtanDown * q11EdgeS004G025082P04AtanH0) + (((-q11EdgeS004G025082P04AtanDown) * q11EdgeS004G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P04AtanUp - q11EdgeS004G025082P04AtanDown)) = q11EdgeS004G025082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_86ae87a6ba704b5b : q11EdgeS004G025082P04AtanShifted.lo = N3.frac (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c18b32c88a4dfaf0 : q11EdgeS004G025082P04AtanShifted.hi = N3.frac (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanShifted_exact : atanS q11EdgeS004G025082P04AtanReduced = q11EdgeS004G025082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P04AtanReduced q11EdgeS004G025082P04AtanRatio q11EdgeS004G025082P04AtanIndex q11EdgeS004G025082P04AtanSeries q11EdgeS004G025082P04AtanShifted
    q11EdgeS004G025082P04AtanIndex_exact q11EdgeS004G025082P04AtanRatio_exact q11EdgeS004G025082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P04AtanSeries.lo = N3.frac (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0d064f501a6fbf6
  have hBridge9 : q11EdgeS004G025082P04AtanSeries.hi = N3.frac (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65a328f7251a9a09
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (-197319381228471707785875951751964392253750971805183856860368867060400790692339183019717421675977394698436119582247863513917958646385013942809103 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G025082P04AtanSeries.lo) = N3.frac (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (-197319381225002393558417250131615207981173507451694117290087985367479254493147805621215682111414673917185657642723219251207329553249295685488113 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G025082P04AtanSeries.hi) = N3.frac (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P04AtanShifted.lo = N3.frac (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86ae87a6ba704b5b
  have hBridge21 : q11EdgeS004G025082P04AtanShifted.hi = N3.frac (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c18b32c88a4dfaf0
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G025082P04AtanSeries.lo) = q11EdgeS004G025082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G025082P04AtanSeries.hi) = q11EdgeS004G025082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0721c97036fa1fe7 : q11EdgeS004G025082P04AtanPositive.lo = N3.frac (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad35231017af40d3 : q11EdgeS004G025082P04AtanPositive.hi = N3.frac (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P04AtanPositive_exact : atanP q11EdgeS004G025082P04AtanMagnitude = q11EdgeS004G025082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P04AtanMagnitude q11EdgeS004G025082P04AtanReduced q11EdgeS004G025082P04AtanShifted q11EdgeS004G025082P04AtanPositive
    q11EdgeS004G025082P04AtanReduced_exact q11EdgeS004G025082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P04AtanMagnitude = N3.frac (7426582852466337182659) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (7426582852466337182659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2434980782916337182658 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P04AtanShifted.lo = N3.frac (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86ae87a6ba704b5b
  have hBridge24 : q11EdgeS004G025082P04AtanShifted.hi = N3.frac (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c18b32c88a4dfaf0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (215276780661212902497089804651589796100163417567083135650325063445597460773975856549882575920745763033479774145498563630452178818743229675946128550567536385759 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P04AtanShifted.hi) = N3.frac (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (215276780660882042909299006410985875098885968302728858931749969896893410458386725637739115659826425145028853001392005101357440152874083506559825215179465531681 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P04AtanShifted.lo) = N3.frac (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P04AtanPositive.lo = N3.frac (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0721c97036fa1fe7
  have hBridge46 : q11EdgeS004G025082P04AtanPositive.hi = N3.frac (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad35231017af40d3
  have hInt47 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P04AtanShifted.hi) = q11EdgeS004G025082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P04AtanShifted.lo) = q11EdgeS004G025082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P04AtanValue_exact : atanI q11EdgeS004G025082P04AtanArgument = q11EdgeS004G025082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P04AtanArgument q11EdgeS004G025082P04AtanMagnitude q11EdgeS004G025082P04AtanPositive q11EdgeS004G025082P04AtanValue
    q11EdgeS004G025082P04AtanMagnitude_exact q11EdgeS004G025082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P04AtanArgument = N3.frac (7426582852466337182659) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (7426582852466337182659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7426582852466337182659 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P04AtanPositive.lo = N3.frac (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0721c97036fa1fe7
  have hBridge10 : q11EdgeS004G025082P04AtanPositive.hi = N3.frac (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad35231017af40d3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1076447674640 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72147428389197970731066864221978115600431739110746830700101987838749333664970153315969530639382656667667638838590982838712300313585559306422661819847153811456 rfl
  have hInt13 : (356151876285848954587644758145015719880462687614325791693970608263085409166236776422013824424807467291569722567906705149653325027965151521032802739888595771681 : Int) * 1099511627776 < ((1076447674640 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 291635353120753277988869701625968153843565761913255858470783856851160630035785507308789090242856007895494003225345239217021767801536076021577338180152846188543 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P04AtanPositive.lo) = N3.frac (1076447674640) 1099511627776 := root129_rdn_cert (1076447674640 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1076447674642 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72148612816320662566381638889018311502552828589167018673169959012861522202628280165296436597839912214319930700858652163707649607413114369437758338193239834623 rfl
  have hInt17 : (356151876286179814177254470293169397125339819707919799759765689316909472927680336557606834504230583483144436816424457001563871904153978800697776415852274802399 : Int) * 1099511627776 ≤ (1076447674642 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 291634168693630586153554926958927957941444672434835670497715885677048441498127380459462184284398752348841711363077569892026418507708520958562241661806760165376 rfl
  have hBridge18 : (rup q11EdgeS004G025082P04AtanPositive.hi) = N3.frac (1076447674642) 1099511627776 := root129_rup_cert (1076447674642 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P04AtanValue.lo = N3.frac (67277979665) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G025082P04AtanValue.hi = N3.frac (538223837321) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1076447674640 : Int) * 68719476736 = (67277979665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P04AtanPositive.lo) = q11EdgeS004G025082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1076447674642 : Int) * 549755813888 = (538223837321 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P04AtanPositive.hi) = q11EdgeS004G025082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P04 : EV := ⟨⟨((45317831651 : Rat) / 549755813888), ((45317831653 : Rat) / 549755813888)⟩, ⟨((448620973249 : Rat) / 1099511627776), ((224310486625 : Rat) / 549755813888)⟩, ⟨((67277979665 : Rat) / 68719476736), ((538223837321 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G025082P04AtU_exact : edge q11EdgeS004G025082P04U q11EdgeS004G025082Y = q11EdgeS004G025082P04 := by
  refine q11Edge082_exact q11EdgeS004G025082P04U q11EdgeS004G025082Y q11EdgeS004G025082P04LogArgument q11EdgeS004G025082P04AtanArgument q11EdgeS004G025082P04LogValue q11EdgeS004G025082P04AtanValue q11EdgeS004G025082P04
    q11EdgeS004G025082P04LogArgument_exact q11EdgeS004G025082P04AtanArgument_exact q11EdgeS004G025082P04LogValue_exact q11EdgeS004G025082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P04U = N3.frac (7426582852466337182659) (5950252330075164205000) := rfl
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
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (7426582852466337182659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7426582852466337182659 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P04LogValue.lo = N3.frac (448620973249) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G025082P04LogValue.hi = N3.frac (224310486625) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (448620973249 : Int) * (1099511627776 : Int) = (448620973249 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.lo) = N3.frac (448620973249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (224310486625 : Int) * (549755813888 : Int) = (224310486625 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.hi) = N3.frac (224310486625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P04AtanValue.lo = N3.frac (67277979665) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G025082P04AtanValue.hi = N3.frac (538223837321) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((448620973249 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-650890654527 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.lo) - (1 : Rat)) = N3.frac (-650890654527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7426582852466337182659 : Int) * (-650890654527 : Int) * (6542371625118880635470038958080000 : Int) = (-4833893373740808885055193664247293 : Int) * 5950252330075164205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4833893373740808885055193664247293) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (638903479015515687057620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (67277979665 : Int) * (638903479015515687057620992 : Int) = (524726410204620024532421875 : Int) * 1190050466015032841 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.lo) = N3.frac (524726410204620024532421875) (638903479015515687057620992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (638903479015515687057620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4833893373740808885055193664247293 : Int) * 638903479015515687057620992 + (524726410204620024532421875 : Int) * 6542371625118880635470038958080000) * (6542371625118880635470038958080000 : Int) = (539305066754500166156806335752707 : Int) * 6542371625118880635470038958080000 * 638903479015515687057620992 := rfl
  have hBridge57 : ((q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.lo)) = N3.frac (539305066754500166156806335752707) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((224310486625 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-325445327263 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.hi) - (1 : Rat)) = N3.frac (-325445327263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7426582852466337182659 : Int) * (-325445327263 : Int) * (3271185812559440317735019479040000 : Int) = (-2416946686866691151101363663532317 : Int) * 5950252330075164205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2416946686866691151101363663532317) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (538223837321 : Int) * (5111227832124125496460967936 : Int) = (4197811281644759574493046875 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.hi) = N3.frac (4197811281644759574493046875) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2416946686866691151101363663532317 : Int) * 5111227832124125496460967936 + (4197811281644759574493046875 : Int) * 3271185812559440317735019479040000) * (3271185812559440317735019479040000 : Int) = (269652533385954976574186336467683 : Int) * 3271185812559440317735019479040000 * 5111227832124125496460967936 := rfl
  have hBridge77 : ((q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.hi)) = N3.frac (269652533385954976574186336467683) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6542371625118880635470038958080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (90635663302 : Int) * 6542371625118880635470038958080000 ≤ (539305066754500166156806335752707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4251388064742350771687087388229632 rfl
  have hInt80 : (539305066754500166156806335752707 : Int) * 1099511627776 < ((90635663302 : Int)+1) * 6542371625118880635470038958080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290983560376529863782951569850367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.lo))) = N3.frac (90635663302) 1099511627776 := root129_rdn_cert (90635663302 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3271185812559440317735019479040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((90635663306 : Int)-1) * 3271185812559440317735019479040000 < (269652533385954976574186336467683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1883268211858121122434220721963007 rfl
  have hInt84 : (269652533385954976574186336467683 : Int) * 1099511627776 ≤ (90635663306 : Int) * 3271185812559440317735019479040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1387917600701319195300798757076992 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.hi))) = N3.frac (90635663306) 1099511627776 := root129_rup_cert (90635663306 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P04.g.lo = N3.frac (45317831651) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (90635663302 : Int) * 549755813888 = (45317831651 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.lo))) = q11EdgeS004G025082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P04.g.hi = N3.frac (45317831653) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (90635663306 : Int) * 549755813888 = (45317831653 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P04AtanValue.hi))) = q11EdgeS004G025082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P04.l.lo = N3.frac (448620973249) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (448620973249 : Int) * 1099511627776 = (448620973249 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.lo) = q11EdgeS004G025082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P04.l.hi = N3.frac (224310486625) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (224310486625 : Int) * 549755813888 = (224310486625 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P04LogValue.hi) = q11EdgeS004G025082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P04.a.lo = N3.frac (67277979665) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (67277979665 : Int) * 68719476736 = (67277979665 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G025082P04AtanValue.lo = q11EdgeS004G025082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P04.a.hi = N3.frac (538223837321) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (538223837321 : Int) * 549755813888 = (538223837321 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G025082P04AtanValue.hi = q11EdgeS004G025082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P04_exact : edge (q11EdgeS004G025082X - pinnedEdge 4) q11EdgeS004G025082Y = q11EdgeS004G025082P04 := by
  rw [q11EdgeS004G025082P04U_exact]
  exact q11EdgeS004G025082P04AtU_exact

end Li2Lean.P0.Q11Data
end
