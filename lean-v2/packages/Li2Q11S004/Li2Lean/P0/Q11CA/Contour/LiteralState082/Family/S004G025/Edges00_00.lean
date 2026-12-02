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
def q11EdgeS004G025082P00U : Rat := ((10401709017503919285159 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082P00LogArgument : Rat := ((133111641705558192871013563803361157557655281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082P00AtanArgument : Rat := ((10401709017503919285159 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082P00U_exact : q11EdgeS004G025082X - pinnedEdge 0 = q11EdgeS004G025082P00U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (8 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (10401709017503919285159 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 0) = N3.frac (10401709017503919285159) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P00U = N3.frac (10401709017503919285159) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10401709017503919285159 : Int) * 5950252330075164205000 = (10401709017503919285159 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 0) = q11EdgeS004G025082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P00LogArgument_exact : q11EdgeS004G025082P00U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P00LogArgument := by
  have hBridge1 : q11EdgeS004G025082P00U = N3.frac (10401709017503919285159) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10401709017503919285159 : Int) * (10401709017503919285159 : Int) * (35405502791564920871873344957713282025000000 : Int) = (108195550484822349833811063803361157557655281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082P00U * q11EdgeS004G025082P00U) = N3.frac (108195550484822349833811063803361157557655281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00U ^ 2) = (q11EdgeS004G025082P00U * q11EdgeS004G025082P00U) := pow_two q11EdgeS004G025082P00U
  have hBridge8 : (q11EdgeS004G025082P00U ^ 2) = N3.frac (108195550484822349833811063803361157557655281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((108195550484822349833811063803361157557655281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (133111641705558192871013563803361157557655281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P00U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (133111641705558192871013563803361157557655281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P00LogArgument = N3.frac (133111641705558192871013563803361157557655281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133111641705558192871013563803361157557655281 : Int) * 35405502791564920871873344957713282025000000 = (133111641705558192871013563803361157557655281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082P00U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P00AtanArgument_exact : q11EdgeS004G025082P00U / q11EdgeS004G025082Y = q11EdgeS004G025082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P00U = N3.frac (10401709017503919285159) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10401709017503919285159 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (10401709017503919285159 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P00U / q11EdgeS004G025082Y) = N3.frac (10401709017503919285159) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P00AtanArgument = N3.frac (10401709017503919285159) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10401709017503919285159 : Int) * 4991602069550000000000 = (10401709017503919285159 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P00U / q11EdgeS004G025082Y) = q11EdgeS004G025082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P00LogK : Int := 2
def q11EdgeS004G025082P00LogDown : Rat := ((1033439623137 : Rat) / 1099511627776)
def q11EdgeS004G025082P00LogUp : Rat := ((516719811569 : Rat) / 549755813888)
def q11EdgeS004G025082P00LogY : Rat := ((-66072004639 : Rat) / 2132951250913)
theorem q11EdgeS004G025082P00LogK_exact : logRed q11EdgeS004G025082P00LogArgument = q11EdgeS004G025082P00LogK := by
  have hBridge1 : q11EdgeS004G025082P00LogArgument = N3.frac (133111641705558192871013563803361157557655281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3864964247196476297933735391497215960031121 : Int) * 133111641705558192871013563803361157557655281 + (-14530841126769101945958582852921982011978902 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P00LogArgument.num = (133111641705558192871013563803361157557655281 : Int) ∧ q11EdgeS004G025082P00LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (3864964247196476297933735391497215960031121) (-14530841126769101945958582852921982011978902) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 133111641705558192871013563803361157557655281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (133111641705558192871013563803361157557655281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 133111641705558192871013563803361157557655281 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (133111641705558192871013563803361157557655281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (133111641705558192871013563803361157557655281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P00LogArgument / pow2z (2 : Int)) = N3.frac (133111641705558192871013563803361157557655281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (133111641705558192871013563803361157557655281 : Int) * 3 ≤ (4 : Int) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167153119548364155336932827913329039727034157 rfl
  have hBridge42 : (q11EdgeS004G025082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (141622011166259683487493379830853128100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141622011166259683487493379830853128099999999 rfl
  have hInt45 : (2 : Int) * 141622011166259683487493379830853128100000000 ≤ (133111641705558192871013563803361157557655281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116090902784155211638053931748377216472965843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 133111641705558192871013563803361157557655281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G025082P00LogDown_exact : rdn (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK) = q11EdgeS004G025082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogArgument = N3.frac (133111641705558192871013563803361157557655281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133111641705558192871013563803361157557655281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (133111641705558192871013563803361157557655281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK) = N3.frac (133111641705558192871013563803361157557655281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141622011166259683487493379830853128100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1033439623137 : Int) * 141622011166259683487493379830853128100000000 ≤ (133111641705558192871013563803361157557655281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50564397109022039229206417367577732492685056 rfl
  have hInt18 : (133111641705558192871013563803361157557655281 : Int) * 1099511627776 < ((1033439623137 : Int)+1) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91057614057237644258286962463275395607314943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK)) = N3.frac (1033439623137) 1099511627776 := root129_rdn_cert (1033439623137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P00LogDown = N3.frac (1033439623137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033439623137 : Int) * 1099511627776 = (1033439623137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK)) = q11EdgeS004G025082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P00LogUp_exact : rup (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK) = q11EdgeS004G025082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogArgument = N3.frac (133111641705558192871013563803361157557655281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133111641705558192871013563803361157557655281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (133111641705558192871013563803361157557655281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK) = N3.frac (133111641705558192871013563803361157557655281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141622011166259683487493379830853128100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1033439623138 : Int)-1) * 141622011166259683487493379830853128100000000 < (133111641705558192871013563803361157557655281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50564397109022039229206417367577732492685055 rfl
  have hInt18 : (133111641705558192871013563803361157557655281 : Int) * 1099511627776 ≤ (1033439623138 : Int) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91057614057237644258286962463275395607314944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK)) = N3.frac (1033439623138) 1099511627776 := root129_rup_cert (1033439623138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P00LogUp = N3.frac (516719811569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033439623138 : Int) * 549755813888 = (516719811569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P00LogArgument / pow2z q11EdgeS004G025082P00LogK)) = q11EdgeS004G025082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P00LogY_exact : logCoordinate q11EdgeS004G025082P00LogDown = q11EdgeS004G025082P00LogY := by
  have hBridge1 : q11EdgeS004G025082P00LogDown = N3.frac (1033439623137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1033439623137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-66072004639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P00LogDown - (1 : Rat)) = N3.frac (-66072004639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1033439623137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2132951250913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P00LogDown + (1 : Rat)) = N3.frac (2132951250913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-66072004639 : Int) * 1099511627776 * (2132951250913 : Int) = (-66072004639 : Int) * 1099511627776 * (2132951250913 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P00LogDown - (1 : Rat)) / (q11EdgeS004G025082P00LogDown + (1 : Rat))) = N3.frac (-66072004639) (2132951250913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P00LogDown = ((q11EdgeS004G025082P00LogDown - (1 : Rat)) / (q11EdgeS004G025082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P00LogDown = N3.frac (-66072004639) (2132951250913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt23 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-66072004639 : Int) * 2132951250913 = (-66072004639 : Int) * 2132951250913 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P00LogDown = q11EdgeS004G025082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P00LogH0 : Rat := ((965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476 : Rat) / 964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255)
def q11EdgeS004G025082P00LogH1 : Rat := ((70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901 : Rat) / 212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895)
def q11EdgeS004G025082P00LogH2 : Rat := ((9328644839100159123193425333876761641520245031155517497528490818257658342816 : Rat) / 46611252909331621941258931033683256269105115955564119755642405484432562209455)
def q11EdgeS004G025082P00LogH3 : Rat := ((292944353862424486800397983501922756288128540784985 : Rat) / 2049079994491847462587720341945169975369675305498339)
def q11EdgeS004G025082P00LogH4 : Rat := ((50083581014657790654352148 : Rat) / 450398622838361816850023331)
def q11EdgeS004G025082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P00LogP1 : Rat := ((4365509797016037520321 : Rat) / 4549481038771331483333569)
def q11EdgeS004G025082P00LogP2 : Rat := ((19057675787843005113162081371732046487943041 : Rat) / 20697777722139873359471922645910807832016922277761)
def q11EdgeS004G025082P00LogP3 : Rat := ((83196470360183970182148721756467491586540596113989980201528036161 : Rat) / 94164147291579034224765517239764154079000234253664888395237182796833459009)
def q11EdgeS004G025082P00LogP4 : Rat := ((363195006434537505636563043949980550829671567883338428669876244170888162872183260327681 : Rat) / 428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121)
def q11EdgeS004G025082P00LogP5 : Rat := ((1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601 : Rat) / 1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849)
def q11EdgeS004G025082P00LogP6 : Rat := ((6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921 : Rat) / 8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081)
theorem q11EdgeS004G025082P00LogH6_exact : hsum (q11EdgeS004G025082P00LogY ^ 2) 6 0 = q11EdgeS004G025082P00LogH6 := by
  have hBridge1 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt2 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge6 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge8 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P00LogH5_exact : hsum (q11EdgeS004G025082P00LogY ^ 2) 5 1 = q11EdgeS004G025082P00LogH5 := by
  have hBridge1 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt2 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge6 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge8 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4365509797016037520321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4549481038771331483333569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH6)) = q11EdgeS004G025082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 5 0 q11EdgeS004G025082P00LogH6 q11EdgeS004G025082P00LogH5 q11EdgeS004G025082P00LogH6_exact hBridge32
theorem q11EdgeS004G025082P00LogH4_exact : hsum (q11EdgeS004G025082P00LogY ^ 2) 4 2 = q11EdgeS004G025082P00LogH4 := by
  have hBridge1 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt2 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge6 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge8 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogH4 = N3.frac (50083581014657790654352148) (450398622838361816850023331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50044291426484646316669259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4365509797016037520321 : Int) * (1 : Int) * (50044291426484646316669259 : Int) = (4365509797016037520321 : Int) * 4549481038771331483333569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH5) = N3.frac (4365509797016037520321) (50044291426484646316669259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50044291426484646316669259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (450398622838361816850023331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50044291426484646316669259 + (4365509797016037520321 : Int) * 9) * (450398622838361816850023331 : Int) = (50083581014657790654352148 : Int) * 9 * 50044291426484646316669259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH5)) = N3.frac (50083581014657790654352148) (450398622838361816850023331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (450398622838361816850023331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (450398622838361816850023331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50083581014657790654352148 : Int) * 450398622838361816850023331 = (50083581014657790654352148 : Int) * 450398622838361816850023331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH5)) = q11EdgeS004G025082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 4 1 q11EdgeS004G025082P00LogH5 q11EdgeS004G025082P00LogH4 q11EdgeS004G025082P00LogH5_exact hBridge32
theorem q11EdgeS004G025082P00LogH3_exact : hsum (q11EdgeS004G025082P00LogY ^ 2) 3 3 = q11EdgeS004G025082P00LogH3 := by
  have hBridge1 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt2 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge6 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge8 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogH3 = N3.frac (292944353862424486800397983501922756288128540784985) (2049079994491847462587720341945169975369675305498339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P00LogH4 = N3.frac (50083581014657790654352148) (450398622838361816850023331) := rfl
  have hInt19 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (450398622838361816850023331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2049079994491847462587720341945169975369675305498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4365509797016037520321 : Int) * (50083581014657790654352148 : Int) * (2049079994491847462587720341945169975369675305498339 : Int) = (218640363589135002152220366898474092460639999508 : Int) * 4549481038771331483333569 * 450398622838361816850023331 := rfl
  have hBridge23 : ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH4) = N3.frac (218640363589135002152220366898474092460639999508) (2049079994491847462587720341945169975369675305498339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2049079994491847462587720341945169975369675305498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2049079994491847462587720341945169975369675305498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2049079994491847462587720341945169975369675305498339 + (218640363589135002152220366898474092460639999508 : Int) * 7) * (2049079994491847462587720341945169975369675305498339 : Int) = (292944353862424486800397983501922756288128540784985 : Int) * 7 * 2049079994491847462587720341945169975369675305498339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH4)) = N3.frac (292944353862424486800397983501922756288128540784985) (2049079994491847462587720341945169975369675305498339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2049079994491847462587720341945169975369675305498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2049079994491847462587720341945169975369675305498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (292944353862424486800397983501922756288128540784985 : Int) * 2049079994491847462587720341945169975369675305498339 = (292944353862424486800397983501922756288128540784985 : Int) * 2049079994491847462587720341945169975369675305498339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH4)) = q11EdgeS004G025082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 3 2 q11EdgeS004G025082P00LogH4 q11EdgeS004G025082P00LogH3 q11EdgeS004G025082P00LogH4_exact hBridge32
theorem q11EdgeS004G025082P00LogH2_exact : hsum (q11EdgeS004G025082P00LogY ^ 2) 2 4 = q11EdgeS004G025082P00LogH2 := by
  have hBridge1 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt2 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge6 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge8 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogH2 = N3.frac (9328644839100159123193425333876761641520245031155517497528490818257658342816) (46611252909331621941258931033683256269105115955564119755642405484432562209455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P00LogH3 = N3.frac (292944353862424486800397983501922756288128540784985) (2049079994491847462587720341945169975369675305498339) := rfl
  have hInt19 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2049079994491847462587720341945169975369675305498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9322250581866324388251786206736651253821023191112823951128481096886512441891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4365509797016037520321 : Int) * (292944353862424486800397983501922756288128540784985 : Int) * (9322250581866324388251786206736651253821023191112823951128481096886512441891 : Int) = (1278851446766946988327825428022077539844368008538709280001944274229180185 : Int) * 4549481038771331483333569 * 2049079994491847462587720341945169975369675305498339 := rfl
  have hBridge23 : ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH3) = N3.frac (1278851446766946988327825428022077539844368008538709280001944274229180185) (9322250581866324388251786206736651253821023191112823951128481096886512441891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9322250581866324388251786206736651253821023191112823951128481096886512441891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46611252909331621941258931033683256269105115955564119755642405484432562209455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9322250581866324388251786206736651253821023191112823951128481096886512441891 + (1278851446766946988327825428022077539844368008538709280001944274229180185 : Int) * 5) * (46611252909331621941258931033683256269105115955564119755642405484432562209455 : Int) = (9328644839100159123193425333876761641520245031155517497528490818257658342816 : Int) * 5 * 9322250581866324388251786206736651253821023191112823951128481096886512441891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH3)) = N3.frac (9328644839100159123193425333876761641520245031155517497528490818257658342816) (46611252909331621941258931033683256269105115955564119755642405484432562209455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46611252909331621941258931033683256269105115955564119755642405484432562209455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46611252909331621941258931033683256269105115955564119755642405484432562209455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9328644839100159123193425333876761641520245031155517497528490818257658342816 : Int) * 46611252909331621941258931033683256269105115955564119755642405484432562209455 = (9328644839100159123193425333876761641520245031155517497528490818257658342816 : Int) * 46611252909331621941258931033683256269105115955564119755642405484432562209455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH3)) = q11EdgeS004G025082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 2 3 q11EdgeS004G025082P00LogH3 q11EdgeS004G025082P00LogH2 q11EdgeS004G025082P00LogH3_exact hBridge32
theorem q11EdgeS004G025082P00LogH1_exact : hsum (q11EdgeS004G025082P00LogY ^ 2) 1 5 = q11EdgeS004G025082P00LogH1 := by
  have hBridge1 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt2 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge6 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge8 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogH1 = N3.frac (70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901) (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P00LogH2 = N3.frac (9328644839100159123193425333876761641520245031155517497528490818257658342816) (46611252909331621941258931033683256269105115955564119755642405484432562209455) := rfl
  have hInt19 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46611252909331621941258931033683256269105115955564119755642405484432562209455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4365509797016037520321 : Int) * (9328644839100159123193425333876761641520245031155517497528490818257658342816 : Int) * (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) = (40724290437974841647734288798319547037896076431885536113085605843706238204616301681838786784363936 : Int) * 4549481038771331483333569 * 46611252909331621941258931033683256269105115955564119755642405484432562209455 := rfl
  have hBridge23 : ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH2) = N3.frac (40724290437974841647734288798319547037896076431885536113085605843706238204616301681838786784363936) (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 + (40724290437974841647734288798319547037896076431885536113085605843706238204616301681838786784363936 : Int) * 3) * (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) = (70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901 : Int) * 3 * 212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH2)) = N3.frac (70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901) (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901 : Int) * 212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 = (70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901 : Int) * 212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH2)) = q11EdgeS004G025082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 1 4 q11EdgeS004G025082P00LogH2 q11EdgeS004G025082P00LogH1 q11EdgeS004G025082P00LogH2_exact hBridge32
theorem q11EdgeS004G025082P00LogH0_exact : hsum (q11EdgeS004G025082P00LogY ^ 2) 0 6 = q11EdgeS004G025082P00LogH0 := by
  have hBridge1 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt2 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge6 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge8 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P00LogH0 = N3.frac (965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476) (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P00LogH1 = N3.frac (70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901) (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895) := rfl
  have hInt19 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4365509797016037520321 : Int) * (70726394725231066215692117654915367432010489291406152104372311031518362259683112965626961158587928901 : Int) * (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) = (308756769080619618645996615194064360636266750479123194725605569398662874081159395973126530588360855267341274710415090697221 : Int) * 4549481038771331483333569 * 212057011304379274122133150098351143654917779644922799704777676277023968064435489991835367115410694895 := rfl
  have hBridge23 : ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH1) = N3.frac (308756769080619618645996615194064360636266750479123194725605569398662874081159395973126530588360855267341274710415090697221) (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 + (308756769080619618645996615194064360636266750479123194725605569398662874081159395973126530588360855267341274710415090697221 : Int) * 1) * (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) = (965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476 : Int) * 1 * 964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH1)) = N3.frac (965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476) (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476 : Int) * 964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 = (965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476 : Int) * 964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P00LogY ^ 2) * q11EdgeS004G025082P00LogH1)) = q11EdgeS004G025082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 0 5 q11EdgeS004G025082P00LogH1 q11EdgeS004G025082P00LogH0 q11EdgeS004G025082P00LogH1_exact hBridge32
theorem q11EdgeS004G025082P00LogP0_exact : (q11EdgeS004G025082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P00LogP0 := by
  have hBridge1 : q11EdgeS004G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P00LogP1_exact : (q11EdgeS004G025082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P00LogP1 := by
  have hBridge1 : q11EdgeS004G025082P00LogP1 = N3.frac (4365509797016037520321) (4549481038771331483333569) := rfl
  have hBridge2 : q11EdgeS004G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt4 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge8 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge10 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4365509797016037520321 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 1 * 4549481038771331483333569 := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogP0 * (q11EdgeS004G025082P00LogY ^ 2)) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4365509797016037520321 : Int) * 4549481038771331483333569 = (4365509797016037520321 : Int) * 4549481038771331483333569 := rfl
  have hBridge19 : (q11EdgeS004G025082P00LogP0 * (q11EdgeS004G025082P00LogY ^ 2)) = q11EdgeS004G025082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 0 q11EdgeS004G025082P00LogP0 q11EdgeS004G025082P00LogP1 q11EdgeS004G025082P00LogP0_exact hBridge19
theorem q11EdgeS004G025082P00LogP2_exact : (q11EdgeS004G025082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P00LogP2 := by
  have hBridge1 : q11EdgeS004G025082P00LogP2 = N3.frac (19057675787843005113162081371732046487943041) (20697777722139873359471922645910807832016922277761) := rfl
  have hBridge2 : q11EdgeS004G025082P00LogP1 = N3.frac (4365509797016037520321) (4549481038771331483333569) := rfl
  have hBridge3 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt4 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge8 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge10 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge9.trans hBridge8
  have hInt11 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20697777722139873359471922645910807832016922277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4365509797016037520321 : Int) * (4365509797016037520321 : Int) * (20697777722139873359471922645910807832016922277761 : Int) = (19057675787843005113162081371732046487943041 : Int) * 4549481038771331483333569 * 4549481038771331483333569 := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogP1 * (q11EdgeS004G025082P00LogY ^ 2)) = N3.frac (19057675787843005113162081371732046487943041) (20697777722139873359471922645910807832016922277761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20697777722139873359471922645910807832016922277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20697777722139873359471922645910807832016922277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19057675787843005113162081371732046487943041 : Int) * 20697777722139873359471922645910807832016922277761 = (19057675787843005113162081371732046487943041 : Int) * 20697777722139873359471922645910807832016922277761 := rfl
  have hBridge19 : (q11EdgeS004G025082P00LogP1 * (q11EdgeS004G025082P00LogY ^ 2)) = q11EdgeS004G025082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 1 q11EdgeS004G025082P00LogP1 q11EdgeS004G025082P00LogP2 q11EdgeS004G025082P00LogP1_exact hBridge19
theorem q11EdgeS004G025082P00LogP3_exact : (q11EdgeS004G025082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P00LogP3 := by
  have hBridge1 : q11EdgeS004G025082P00LogP3 = N3.frac (83196470360183970182148721756467491586540596113989980201528036161) (94164147291579034224765517239764154079000234253664888395237182796833459009) := rfl
  have hBridge2 : q11EdgeS004G025082P00LogP2 = N3.frac (19057675787843005113162081371732046487943041) (20697777722139873359471922645910807832016922277761) := rfl
  have hBridge3 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt4 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge8 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge10 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge9.trans hBridge8
  have hInt11 : (20697777722139873359471922645910807832016922277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94164147291579034224765517239764154079000234253664888395237182796833459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19057675787843005113162081371732046487943041 : Int) * (4365509797016037520321 : Int) * (94164147291579034224765517239764154079000234253664888395237182796833459009 : Int) = (83196470360183970182148721756467491586540596113989980201528036161 : Int) * 20697777722139873359471922645910807832016922277761 * 4549481038771331483333569 := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogP2 * (q11EdgeS004G025082P00LogY ^ 2)) = N3.frac (83196470360183970182148721756467491586540596113989980201528036161) (94164147291579034224765517239764154079000234253664888395237182796833459009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94164147291579034224765517239764154079000234253664888395237182796833459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94164147291579034224765517239764154079000234253664888395237182796833459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83196470360183970182148721756467491586540596113989980201528036161 : Int) * 94164147291579034224765517239764154079000234253664888395237182796833459009 = (83196470360183970182148721756467491586540596113989980201528036161 : Int) * 94164147291579034224765517239764154079000234253664888395237182796833459009 := rfl
  have hBridge19 : (q11EdgeS004G025082P00LogP2 * (q11EdgeS004G025082P00LogY ^ 2)) = q11EdgeS004G025082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 2 q11EdgeS004G025082P00LogP2 q11EdgeS004G025082P00LogP3 q11EdgeS004G025082P00LogP2_exact hBridge19
theorem q11EdgeS004G025082P00LogP4_exact : (q11EdgeS004G025082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P00LogP4 := by
  have hBridge1 : q11EdgeS004G025082P00LogP4 = N3.frac (363195006434537505636563043949980550829671567883338428669876244170888162872183260327681) (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121) := rfl
  have hBridge2 : q11EdgeS004G025082P00LogP3 = N3.frac (83196470360183970182148721756467491586540596113989980201528036161) (94164147291579034224765517239764154079000234253664888395237182796833459009) := rfl
  have hBridge3 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt4 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge8 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge10 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge9.trans hBridge8
  have hInt11 : (94164147291579034224765517239764154079000234253664888395237182796833459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83196470360183970182148721756467491586540596113989980201528036161 : Int) * (4365509797016037520321 : Int) * (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 : Int) = (363195006434537505636563043949980550829671567883338428669876244170888162872183260327681 : Int) * 94164147291579034224765517239764154079000234253664888395237182796833459009 * 4549481038771331483333569 := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogP3 * (q11EdgeS004G025082P00LogY ^ 2)) = N3.frac (363195006434537505636563043949980550829671567883338428669876244170888162872183260327681) (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363195006434537505636563043949980550829671567883338428669876244170888162872183260327681 : Int) * 428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 = (363195006434537505636563043949980550829671567883338428669876244170888162872183260327681 : Int) * 428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 := rfl
  have hBridge19 : (q11EdgeS004G025082P00LogP3 * (q11EdgeS004G025082P00LogY ^ 2)) = q11EdgeS004G025082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 3 q11EdgeS004G025082P00LogP3 q11EdgeS004G025082P00LogP4 q11EdgeS004G025082P00LogP3_exact hBridge19
theorem q11EdgeS004G025082P00LogP5_exact : (q11EdgeS004G025082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P00LogP5 := by
  have hBridge1 : q11EdgeS004G025082P00LogP5 = N3.frac (1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601) (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849) := rfl
  have hBridge2 : q11EdgeS004G025082P00LogP4 = N3.frac (363195006434537505636563043949980550829671567883338428669876244170888162872183260327681) (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121) := rfl
  have hBridge3 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt4 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge8 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge10 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge9.trans hBridge8
  have hInt11 : (428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (363195006434537505636563043949980550829671567883338428669876244170888162872183260327681 : Int) * (4365509797016037520321 : Int) * (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 : Int) = (1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601 : Int) * 428398002635109644691178081006769987181652080090753130716722578337422157705930282811788620435173121 * 4549481038771331483333569 := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogP4 * (q11EdgeS004G025082P00LogY ^ 2)) = N3.frac (1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601) (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601 : Int) * 1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 = (1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601 : Int) * 1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 := rfl
  have hBridge19 : (q11EdgeS004G025082P00LogP4 * (q11EdgeS004G025082P00LogY ^ 2)) = q11EdgeS004G025082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 4 q11EdgeS004G025082P00LogP4 q11EdgeS004G025082P00LogP5 q11EdgeS004G025082P00LogP4_exact hBridge19
theorem q11EdgeS004G025082P00LogP6_exact : (q11EdgeS004G025082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P00LogP6 := by
  have hBridge1 : q11EdgeS004G025082P00LogP6 = N3.frac (6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921) (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081) := rfl
  have hBridge2 : q11EdgeS004G025082P00LogP5 = N3.frac (1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601) (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849) := rfl
  have hBridge3 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hInt4 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge8 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge10 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge9.trans hBridge8
  have hInt11 : (1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1585531358817276267316538310774664704464333137078550094604615393712689766476293458448573832553898217156305601 : Int) * (4365509797016037520321 : Int) * (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 : Int) = (6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921 : Int) * 1948988590035942228403109368869768361620466808442200634515496609258986582592809342836020306193635207226811305112608705798849 * 4549481038771331483333569 := rfl
  have hBridge15 : (q11EdgeS004G025082P00LogP5 * (q11EdgeS004G025082P00LogY ^ 2)) = N3.frac (6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921) (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921 : Int) * 8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 = (6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921 : Int) * 8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 := rfl
  have hBridge19 : (q11EdgeS004G025082P00LogP5 * (q11EdgeS004G025082P00LogY ^ 2)) = q11EdgeS004G025082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00LogY ^ 2) 5 q11EdgeS004G025082P00LogP5 q11EdgeS004G025082P00LogP6 q11EdgeS004G025082P00LogP5_exact hBridge19
def q11EdgeS004G025082P00LogPositive : QI := ⟨((1456106265053 : Rat) / 1099511627776), ((1456106265055 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082P00LogPositive_exact : logPos q11EdgeS004G025082P00LogArgument q11EdgeS004G025082P00LogK = q11EdgeS004G025082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P00LogArgument q11EdgeS004G025082P00LogK q11EdgeS004G025082P00LogDown q11EdgeS004G025082P00LogUp q11EdgeS004G025082P00LogY q11EdgeS004G025082P00LogH0 q11EdgeS004G025082P00LogP6 q11EdgeS004G025082P00LogPositive
    q11EdgeS004G025082P00LogDown_exact q11EdgeS004G025082P00LogUp_exact q11EdgeS004G025082P00LogY_exact q11EdgeS004G025082P00LogH0_exact q11EdgeS004G025082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P00LogDown = N3.frac (1033439623137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P00LogUp = N3.frac (516719811569) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G025082P00LogY = N3.frac (-66072004639) (2132951250913) := rfl
  have hBridge7 : q11EdgeS004G025082P00LogH0 = N3.frac (965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476) (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255) := rfl
  have hBridge8 : q11EdgeS004G025082P00LogP6 = N3.frac (6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921) (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1033439623137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033439623136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2132951250913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2132951250912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-66072004639 : Int) * 1 < (0 : Int) * 2132951250913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66072004638 rfl
  have hBridge16 : q11EdgeS004G025082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082P00LogY) = N3.frac (66072004639) (2132951250913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-66072004639) (2132951250913))
  have hInt18 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-66072004639 : Int) * (965058108836872022678185134205729403362767336929368437279896427152597021257521784099803178096437788432538937305451724461127476 : Int) * (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 : Int) = (-63763323843974375176642361391341790719363465685474907403297497276265915949424560932685752022174780746689613204193936498586164369442361164 : Int) * 2132951250913 * 964749352067791403059539137590535339002131070178889314085170821583198358383440624703830051565849427577271596030741309370430255 := rfl
  have hBridge22 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0) = N3.frac (-63763323843974375176642361391341790719363465685474907403297497276265915949424560932685752022174780746689613204193936498586164369442361164) (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63763323843974375176642361391341790719363465685474907403297497276265915949424560932685752022174780746689613204193936498586164369442361164 : Int) * (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 : Int) = (-127526647687948750353284722782683581438726931370949814806594994552531831898849121865371504044349561493379226408387872997172328738884722328 : Int) * 1 * 2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) = N3.frac (-127526647687948750353284722782683581438726931370949814806594994552531831898849121865371504044349561493379226408387872997172328738884722328) (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18912636940147361684720710112267492409509146475058605790957584694082945918532503021869304176430297391847875355802107726305140408939550127365690115221881369529953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66072004639 : Int) * (6921652680392969869212553706475589438027579645437962598657336268385197370610957938869693787596508569509737575476882918909323617921 : Int) * (18912636940147361684720710112267492409509146475058605790957584694082945918532503021869304176430297391847875355802107726305140408939550127365690115221881369529953 : Int) = (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519 : Int) * 2132951250913 * 8866886635150191166736035611239352937132349951015884814845197169006690098158312320664040037325761119842497784881819145518698343002906672247683262081 := rfl
  have hBridge32 : ((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) = N3.frac (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519) (18912636940147361684720710112267492409509146475058605790957584694082945918532503021869304176430297391847875355802107726305140408939550127365690115221881369529953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2132951250913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-66072004639 : Int) * (-66072004639 : Int) * (4549481038771331483333569 : Int) = (4365509797016037520321 : Int) * 2132951250913 * 2132951250913 := rfl
  have hBridge37 : (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) = N3.frac (4365509797016037520321) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082P00LogY ^ 2) = (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogY) := pow_two q11EdgeS004G025082P00LogY
  have hBridge39 : (q11EdgeS004G025082P00LogY ^ 2) = N3.frac (4365509797016037520321) (4549481038771331483333569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4549481038771331483333569 - (4365509797016037520321 : Int) * 1) * (4549481038771331483333569 : Int) = (4545115528974315445813248 : Int) * 1 * 4549481038771331483333569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2)) = N3.frac (4545115528974315445813248) (4549481038771331483333569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18912636940147361684720710112267492409509146475058605790957584694082945918532503021869304176430297391847875355802107726305140408939550127365690115221881369529953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4549481038771331483333569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18894489089624191153068029558467384461983457984295132938827192390980866547134810864361913467925911343083299877507772009978402994327807220012597055536756451966976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4545115528974315445813248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519 : Int) * 4549481038771331483333569 * (18894489089624191153068029558467384461983457984295132938827192390980866547134810864361913467925911343083299877507772009978402994327807220012597055536756451966976 : Int) = (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519 : Int) * 18912636940147361684720710112267492409509146475058605790957584694082945918532503021869304176430297391847875355802107726305140408939550127365690115221881369529953 * (4545115528974315445813248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))) = N3.frac (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519) (18894489089624191153068029558467384461983457984295132938827192390980866547134810864361913467925911343083299877507772009978402994327807220012597055536756451966976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18894489089624191153068029558467384461983457984295132938827192390980866547134810864361913467925911343083299877507772009978402994327807220012597055536756451966976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519 : Int) * (9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 : Int) = (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519 : Int) * 1 * 18894489089624191153068029558467384461983457984295132938827192390980866547134810864361913467925911343083299877507772009978402994327807220012597055536756451966976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2)))) = N3.frac (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519) (9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G025082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G025082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((516719811569 : Int) * 1099511627776 - (1033439623137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G025082P00LogUp - q11EdgeS004G025082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1033439623137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1033439623137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1033439623137 : Int) = (1 : Int) * 1099511627776 * (1033439623137 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082P00LogUp - q11EdgeS004G025082P00LogDown) / q11EdgeS004G025082P00LogDown) = N3.frac (1) (1033439623137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (57733161107185028523263423650872563633838343840901795090860865639108203338467477641105846707551395770532305181273747808267342482668299838927379891917866936565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127526647687948750353284722782683581438726931370949814806594994552531831898849121865371504044349561493379226408387872997172328738884722328 : Int) * 9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 - (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519 : Int) * 2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815) * (57733161107185028523263423650872563633838343840901795090860865639108203338467477641105846707551395770532305181273747808267342482668299838927379891917866936565760 : Int) = (-3577921893608224362634672047343952786240824219485876733265147677822167139055218023751126824195804613363136680811773849628110070772796788012102421108268940765217 : Int) * 2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 * 9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) = N3.frac (-3577921893608224362634672047343952786240824219485876733265147677822167139055218023751126824195804613363136680811773849628110070772796788012102421108268940765217) (57733161107185028523263423650872563633838343840901795090860865639108203338467477641105846707551395770532305181273747808267342482668299838927379891917866936565760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (57733161107185028523263423650872563633838343840901795090860865639108203338467477641105846707551395770532305181273747808267342482668299838927379891917866936565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5505863295286658146215765347563988078483423599329165944181524814520664533468959583387932463412417962125044363143324642969831703440504058735597600166117376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3577921893608224362634672047343952786240824219485876733265147677822167139055218023751126824195804613363136680811773849628110070772796788012102421108268940765217 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 57733161107185028523263423650872563633838343840901795090860865639108203338467477641105846707551395770532305181273747808267342482668299838927379891917866936565760) * (5505863295286658146215765347563988078483423599329165944181524814520664533468959583387932463412417962125044363143324642969831703440504058735597600166117376000000000000000000000 : Int) = (7291530017748695533292103114205237191740375886046246126344312824947068086354182245458818523615679738890545484553210626991316811227572477694497394447891766221283139782476118959 : Int) * 57733161107185028523263423650872563633838343840901795090860865639108203338467477641105846707551395770532305181273747808267342482668299838927379891917866936565760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) + ((q11EdgeS004G025082P00LogK : Rat) * L2.lo)) = N3.frac (7291530017748695533292103114205237191740375886046246126344312824947068086354182245458818523615679738890545484553210626991316811227572477694497394447891766221283139782476118959) (5505863295286658146215765347563988078483423599329165944181524814520664533468959583387932463412417962125044363143324642969831703440504058735597600166117376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127526647687948750353284722782683581438726931370949814806594994552531831898849121865371504044349561493379226408387872997172328738884722328 : Int) * 9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 + (457327468008471089541599071771291789689617645343319040005196017096129709709937815201232286350585994864850635042581220855436690903628575535519 : Int) * 2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815) * (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 : Int) = (-32201297042474019213406026945163755226591520080530793733528388112634409850925400333185873349669081848132678628741505211519420782271236798010885790575277157979863 : Int) * 2057763337310501916332991378941013572113927983310845353162933654119170877617367760966896478629539830942346449721313681424362740895271572815 * 9447244544812095576534014779233692230991728992147566469413596195490433273567405432180956733962955671541649938753886004989201497163903610006298527768378225983488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) = N3.frac (-32201297042474019213406026945163755226591520080530793733528388112634409850925400333185873349669081848132678628741505211519420782271236798010885790575277157979863) (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1033439623137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32201297042474019213406026945163755226591520080530793733528388112634409850925400333185873349669081848132678628741505211519420782271236798010885790575277157979863 : Int) * 1033439623137 + (1 : Int) * 519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840) * (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 : Int) = (-32201297041971233720831794919393343068389118151694728551694755993512013679328053368933303013813718109717379131586561389976750527288125648796386908226965966755543 : Int) * 519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 * 1033439623137 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) + ((q11EdgeS004G025082P00LogUp - q11EdgeS004G025082P00LogDown) / q11EdgeS004G025082P00LogDown)) = N3.frac (-32201297041971233720831794919393343068389118151694728551694755993512013679328053368933303013813718109717379131586561389976750527288125648796386908226965966755543) (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49552769657579923315941888128075892706350812393962493497633723330685980801220636250491392170711761659125399268289921786728485330964536528620378401495056384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32201297041971233720831794919393343068389118151694728551694755993512013679328053368933303013813718109717379131586561389976750527288125648796386908226965966755543 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840) * (49552769657579923315941888128075892706350812393962493497633723330685980801220636250491392170711761659125399268289921786728485330964536528620378401495056384000000000000000000000 : Int) = (65623770159786209165618560673132890123574172602387279532345384418666500167687175238190759121297463208953007909530009570815091428891052852368357089585191154135173788099669714649 : Int) * 519598449964665256709370812857853072704545094568116155817747790751973830046207298769952620367962561934790746631463730274406082344014698550346419027260802429091840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) + ((q11EdgeS004G025082P00LogUp - q11EdgeS004G025082P00LogDown) / q11EdgeS004G025082P00LogDown)) + ((q11EdgeS004G025082P00LogK : Rat) * L2.hi)) = N3.frac (65623770159786209165618560673132890123574172602387279532345384418666500167687175238190759121297463208953007909530009570815091428891052852368357089585191154135173788099669714649) (49552769657579923315941888128075892706350812393962493497633723330685980801220636250491392170711761659125399268289921786728485330964536528620378401495056384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5505863295286658146215765347563988078483423599329165944181524814520664533468959583387932463412417962125044363143324642969831703440504058735597600166117376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1456106265053 : Int) * 5505863295286658146215765347563988078483423599329165944181524814520664533468959583387932463412417962125044363143324642969831703440504058735597600166117376000000000000000000000 ≤ (7291530017748695533292103114205237191740375886046246126344312824947068086354182245458818523615679738890545484553210626991316811227572477694497394447891766221283139782476118959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175744442365849078978080348719543057136583879365575679580358348938801292971095583191632734578355449109823766347953077800832757715922573756995961665816709614460116457104605184 rfl
  have hInt115 : (7291530017748695533292103114205237191740375886046246126344312824947068086354182245458818523615679738890545484553210626991316811227572477694497394447891766221283139782476118959 : Int) * 1099511627776 < ((1456106265053 : Int)+1) * 5505863295286658146215765347563988078483423599329165944181524814520664533468959583387932463412417962125044363143324642969831703440504058735597600166117376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5330118852920809067237684998844445021346839719963590264601166465581863240497864000196299728834062513015220596795371565168998945724581484978601638500300666385539883542895394815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) + ((q11EdgeS004G025082P00LogK : Rat) * L2.lo))) = N3.frac (1456106265053) 1099511627776 := root129_rdn_cert (1456106265053 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49552769657579923315941888128075892706350812393962493497633723330685980801220636250491392170711761659125399268289921786728485330964536528620378401495056384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1456106265055 : Int)-1) * 49552769657579923315941888128075892706350812393962493497633723330685980801220636250491392170711761659125399268289921786728485330964536528620378401495056384000000000000000000000 < (65623770159786209165618560673132890123574172602387279532345384418666500167687175238190759121297463208953007909530009570815091428891052852368357089585191154135173788099669714649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4749815773800881353270565233070888291840915965199799247726626470571948409942256787012363717670718522601255824763199224868936252410350691505981555902240554115945681691422490623 rfl
  have hInt119 : (65623770159786209165618560673132890123574172602387279532345384418666500167687175238190759121297463208953007909530009570815091428891052852368357089585191154135173788099669714649 : Int) * 1099511627776 ≤ (1456106265055 : Int) * 49552769657579923315941888128075892706350812393962493497633723330685980801220636250491392170711761659125399268289921786728485330964536528620378401495056384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44802953883779041962671322895005004414509896428762694249907096860114032391278379463479028453041043136524143443526722561859549078554185837114396845592815829884054318308577509376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) + ((q11EdgeS004G025082P00LogUp - q11EdgeS004G025082P00LogDown) / q11EdgeS004G025082P00LogDown)) + ((q11EdgeS004G025082P00LogK : Rat) * L2.hi))) = N3.frac (1456106265055) 1099511627776 := root129_rup_cert (1456106265055 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082P00LogPositive.lo = N3.frac (1456106265053) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G025082P00LogPositive.hi = N3.frac (1456106265055) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1456106265053 : Int) * 1099511627776 = (1456106265053 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) + ((q11EdgeS004G025082P00LogK : Rat) * L2.lo))) = q11EdgeS004G025082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1456106265055 : Int) * 1099511627776 = (1456106265055 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082P00LogY * q11EdgeS004G025082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P00LogY) * q11EdgeS004G025082P00LogP6) / ((1 : Rat) - (q11EdgeS004G025082P00LogY ^ 2))))) + ((q11EdgeS004G025082P00LogUp - q11EdgeS004G025082P00LogDown) / q11EdgeS004G025082P00LogDown)) + ((q11EdgeS004G025082P00LogK : Rat) * L2.hi))) = q11EdgeS004G025082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082P00LogValue : QI := ⟨((1456106265053 : Rat) / 1099511627776), ((1456106265055 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082P00LogValue_exact : logI q11EdgeS004G025082P00LogArgument = q11EdgeS004G025082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P00LogArgument q11EdgeS004G025082P00LogK q11EdgeS004G025082P00LogPositive q11EdgeS004G025082P00LogValue q11EdgeS004G025082P00LogK_exact q11EdgeS004G025082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P00LogArgument = N3.frac (133111641705558192871013563803361157557655281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (133111641705558192871013563803361157557655281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133111641705558192871013563803361157557655280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P00LogPositive.lo = N3.frac (1456106265053) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G025082P00LogPositive.hi = N3.frac (1456106265055) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082P00LogValue.lo = N3.frac (1456106265053) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G025082P00LogValue.hi = N3.frac (1456106265055) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1456106265053 : Int) * 1099511627776 = (1456106265053 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G025082P00LogPositive.lo = q11EdgeS004G025082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1456106265055 : Int) * 1099511627776 = (1456106265055 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082P00LogPositive.hi = q11EdgeS004G025082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P00AtanMagnitude : Rat := ((10401709017503919285159 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082P00AtanReduced : Rat := ((4991602069550000000000 : Rat) / 10401709017503919285159)
def q11EdgeS004G025082P00AtanRatio : Rat := ((-418504878403919285159 : Rat) / 25795020104557838570318)
def q11EdgeS004G025082P00AtanDown : Rat := ((-1114922033 : Rat) / 68719476736)
def q11EdgeS004G025082P00AtanUp : Rat := ((-17838752527 : Rat) / 1099511627776)
def q11EdgeS004G025082P00AtanIndex : Nat := 2
theorem q11EdgeS004G025082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P00AtanArgument = q11EdgeS004G025082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P00AtanArgument = N3.frac (10401709017503919285159) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (10401709017503919285159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10401709017503919285159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P00AtanMagnitude = N3.frac (10401709017503919285159) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10401709017503919285159 : Int) * 4991602069550000000000 = (10401709017503919285159 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P00AtanArgument = q11EdgeS004G025082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P00AtanMagnitude = q11EdgeS004G025082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P00AtanMagnitude = N3.frac (10401709017503919285159) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (10401709017503919285159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5410106947953919285158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (10401709017503919285159 : Int) = (4991602069550000000000 : Int) * 1 * (10401709017503919285159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P00AtanMagnitude) = N3.frac (4991602069550000000000) (10401709017503919285159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P00AtanReduced = N3.frac (4991602069550000000000) (10401709017503919285159) := rfl
  have hInt14 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 10401709017503919285159 = (4991602069550000000000 : Int) * 10401709017503919285159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P00AtanMagnitude) = q11EdgeS004G025082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P00AtanIndex_exact : atIdx q11EdgeS004G025082P00AtanReduced = q11EdgeS004G025082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P00AtanReduced = N3.frac (4991602069550000000000) (10401709017503919285159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10401709017503919285159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10401709017503919285158 rfl
  have hInt12 : (1 : Int) * 10401709017503919285159 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29531107538896080714841 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10401709017503919285159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10401709017503919285158 rfl
  have hInt24 : (3 : Int) * 10401709017503919285159 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8727689503888242144523 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10401709017503919285159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10401709017503919285158 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4991602069550000000000 : Int) * 8 < (5 : Int) * 10401709017503919285159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12075728531119596425794 rfl
  have hBridge37 : q11EdgeS004G025082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G025082P00AtanIndex]
theorem q11EdgeS004G025082P00AtanRatio_exact : (q11EdgeS004G025082P00AtanReduced - (q11EdgeS004G025082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P00AtanReduced * ((q11EdgeS004G025082P00AtanIndex : Rat) / 4)) = q11EdgeS004G025082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P00AtanReduced = N3.frac (4991602069550000000000) (10401709017503919285159) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G025082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20803418035007838570318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 2 - (1 : Int) * 10401709017503919285159) * (20803418035007838570318 : Int) = (-418504878403919285159 : Int) * 10401709017503919285159 * 2 := rfl
  have hBridge16 : (q11EdgeS004G025082P00AtanReduced - ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-418504878403919285159) (20803418035007838570318) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (1 : Int) * (10401709017503919285159 : Int) = (2495801034775000000000 : Int) * 10401709017503919285159 * 2 := rfl
  have hBridge22 : (q11EdgeS004G025082P00AtanReduced * ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2495801034775000000000) (10401709017503919285159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10401709017503919285159 + (2495801034775000000000 : Int) * 1) * (10401709017503919285159 : Int) = (12897510052278919285159 : Int) * 1 * 10401709017503919285159 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P00AtanReduced * ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12897510052278919285159) (10401709017503919285159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20803418035007838570318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10401709017503919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25795020104557838570318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12897510052278919285159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-418504878403919285159 : Int) * 10401709017503919285159 * (25795020104557838570318 : Int) = (-418504878403919285159 : Int) * 20803418035007838570318 * (12897510052278919285159 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P00AtanReduced - ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P00AtanReduced * ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-418504878403919285159) (25795020104557838570318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P00AtanRatio = N3.frac (-418504878403919285159) (25795020104557838570318) := rfl
  have hInt35 : (25795020104557838570318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25795020104557838570318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-418504878403919285159 : Int) * 25795020104557838570318 = (-418504878403919285159 : Int) * 25795020104557838570318 := rfl
  have hBridge38 : ((q11EdgeS004G025082P00AtanReduced - ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P00AtanReduced * ((q11EdgeS004G025082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P00AtanDown_exact : rdn q11EdgeS004G025082P00AtanRatio = q11EdgeS004G025082P00AtanDown := by
  have hBridge1 : q11EdgeS004G025082P00AtanRatio = N3.frac (-418504878403919285159) (25795020104557838570318) := rfl
  have hInt2 : 0 < (25795020104557838570318 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-17838752528 : Int) * 25795020104557838570318 ≤ (-418504878403919285159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13901725075185719287520 rfl
  have hInt4 : (-418504878403919285159 : Int) * 1099511627776 < ((-17838752528 : Int)+1) * 25795020104557838570318 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11893295029372119282797 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P00AtanRatio) = N3.frac (-17838752528) 1099511627776 := root129_rdn_cert (-17838752528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17838752528 : Int) * 68719476736 = (-1114922033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P00AtanRatio) = q11EdgeS004G025082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P00AtanUp_exact : rup q11EdgeS004G025082P00AtanRatio = q11EdgeS004G025082P00AtanUp := by
  have hBridge1 : q11EdgeS004G025082P00AtanRatio = N3.frac (-418504878403919285159) (25795020104557838570318) := rfl
  have hInt2 : 0 < (25795020104557838570318 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-17838752527 : Int)-1) * 25795020104557838570318 < (-418504878403919285159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13901725075185719287519 rfl
  have hInt4 : (-418504878403919285159 : Int) * 1099511627776 ≤ (-17838752527 : Int) * 25795020104557838570318 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11893295029372119282798 rfl
  have hBridge5 : (rup q11EdgeS004G025082P00AtanRatio) = N3.frac (-17838752527) 1099511627776 := root129_rup_cert (-17838752527 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P00AtanUp = N3.frac (-17838752527) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17838752527 : Int) * 1099511627776 = (-17838752527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P00AtanRatio) = q11EdgeS004G025082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P00AtanH0 : Rat := ((8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS004G025082P00AtanH1 : Rat := ((574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS004G025082P00AtanH2 : Rat := ((72967699056473400577567136622268809321540776624154238605085501851493 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS004G025082P00AtanH3 : Rat := ((2207321870986666435277383370719198264104667519 : Rat) / (693 * 2 ^ 144))
def q11EdgeS004G025082P00AtanH4 : Rat := ((51934843851309077672855 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G025082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P00AtanP1 : Rat := ((1243051139668853089 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G025082P00AtanP2 : Rat := ((1545176135832034509657601196664841921 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G025082P00AtanP3 : Rat := ((1920732956635125041417527534461081643873374035557543969 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G025082P00AtanP4 : Rat := ((2387569290744817961330986206129075518755638374458735679243089811918970241 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G025082P00AtanP5 : Rat := ((2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G025082P00AtanP6 : Rat := ((3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G025082P00AtanH6_exact : hsum (-q11EdgeS004G025082P00AtanDown ^ 2) 6 0 = q11EdgeS004G025082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge8 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (-1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P00AtanH5_exact : hsum (-q11EdgeS004G025082P00AtanDown ^ 2) 5 1 = q11EdgeS004G025082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge8 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (-1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1243051139668853089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH6)) = q11EdgeS004G025082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P00AtanDown ^ 2) 5 0 q11EdgeS004G025082P00AtanH6 q11EdgeS004G025082P00AtanH5 q11EdgeS004G025082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cecfd1f2118fb8ef : q11EdgeS004G025082P00AtanH4 = N3.frac (51934843851309077672855) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanH4_exact : hsum (-q11EdgeS004G025082P00AtanDown ^ 2) 4 2 = q11EdgeS004G025082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge8 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (-1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P00AtanH4 = N3.frac (51934843851309077672855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cecfd1f2118fb8ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1243051139668853089 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-1243051139668853089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH5) = N3.frac (-1243051139668853089) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-1243051139668853089 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51934843851309077672855 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH5)) = N3.frac (51934843851309077672855) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51934843851309077672855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51934843851309077672855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH5)) = q11EdgeS004G025082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P00AtanDown ^ 2) 4 1 q11EdgeS004G025082P00AtanH5 q11EdgeS004G025082P00AtanH4 q11EdgeS004G025082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_afd7e9a8c4d51235 : q11EdgeS004G025082P00AtanH3 = N3.frac (2207321870986666435277383370719198264104667519) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanH3_exact : hsum (-q11EdgeS004G025082P00AtanDown ^ 2) 3 3 = q11EdgeS004G025082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge8 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (-1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P00AtanH3 = N3.frac (2207321870986666435277383370719198264104667519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_afd7e9a8c4d51235
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P00AtanH4 = N3.frac (51934843851309077672855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cecfd1f2118fb8ef
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1243051139668853089 : Int) * (51934843851309077672855 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-64557666837893676378962610427074998199095 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH4) = N3.frac (-64557666837893676378962610427074998199095) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-64557666837893676378962610427074998199095 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207321870986666435277383370719198264104667519 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH4)) = N3.frac (2207321870986666435277383370719198264104667519) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207321870986666435277383370719198264104667519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207321870986666435277383370719198264104667519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH4)) = q11EdgeS004G025082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P00AtanDown ^ 2) 3 2 q11EdgeS004G025082P00AtanH4 q11EdgeS004G025082P00AtanH3 q11EdgeS004G025082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8fbb4dfc77a76013 : q11EdgeS004G025082P00AtanH2 = N3.frac (72967699056473400577567136622268809321540776624154238605085501851493) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanH2_exact : hsum (-q11EdgeS004G025082P00AtanDown ^ 2) 2 4 = q11EdgeS004G025082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge8 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (-1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P00AtanH2 = N3.frac (72967699056473400577567136622268809321540776624154238605085501851493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8fbb4dfc77a76013
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P00AtanH3 = N3.frac (2207321870986666435277383370719198264104667519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_afd7e9a8c4d51235
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1243051139668853089 : Int) * (2207321870986666435277383370719198264104667519 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-2743813967345960818011312502960055090704897685259098830401116191 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH3) = N3.frac (-2743813967345960818011312502960055090704897685259098830401116191) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-2743813967345960818011312502960055090704897685259098830401116191 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72967699056473400577567136622268809321540776624154238605085501851493 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH3)) = N3.frac (72967699056473400577567136622268809321540776624154238605085501851493) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72967699056473400577567136622268809321540776624154238605085501851493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72967699056473400577567136622268809321540776624154238605085501851493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH3)) = q11EdgeS004G025082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P00AtanDown ^ 2) 2 3 q11EdgeS004G025082P00AtanH3 q11EdgeS004G025082P00AtanH2 q11EdgeS004G025082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14589b64847b5d67 : q11EdgeS004G025082P00AtanH1 = N3.frac (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanH1_exact : hsum (-q11EdgeS004G025082P00AtanDown ^ 2) 1 5 = q11EdgeS004G025082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge8 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (-1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P00AtanH1 = N3.frac (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_14589b64847b5d67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P00AtanH2 = N3.frac (72967699056473400577567136622268809321540776624154238605085501851493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8fbb4dfc77a76013
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1243051139668853089 : Int) * (72967699056473400577567136622268809321540776624154238605085501851493 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-90702581471163156822292706449920019626004598920664043894253858772339471523013312311877 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH2) = N3.frac (-90702581471163156822292706449920019626004598920664043894253858772339471523013312311877) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-90702581471163156822292706449920019626004598920664043894253858772339471523013312311877 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH2)) = N3.frac (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH2)) = q11EdgeS004G025082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P00AtanDown ^ 2) 1 4 q11EdgeS004G025082P00AtanH2 q11EdgeS004G025082P00AtanH1 q11EdgeS004G025082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb7b136eb4b3e7ec : q11EdgeS004G025082P00AtanH0 = N3.frac (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanH0_exact : hsum (-q11EdgeS004G025082P00AtanDown ^ 2) 0 6 = q11EdgeS004G025082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge8 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (-1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P00AtanH0 = N3.frac (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_bb7b136eb4b3e7ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P00AtanH1 = N3.frac (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_14589b64847b5d67
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1243051139668853089 : Int) * (574317635471832408532644203903128150296400849572015949599841639452826879577953035428367803 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-713906191305182202396127775280900726007457383749666062494716939988586183888037888165684854473267860264693467 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH1) = N3.frac (-713906191305182202396127775280900726007457383749666062494716939988586183888037888165684854473267860264693467) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-713906191305182202396127775280900726007457383749666062494716939988586183888037888165684854473267860264693467 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH1)) = N3.frac (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P00AtanDown ^ 2)) * q11EdgeS004G025082P00AtanH1)) = q11EdgeS004G025082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P00AtanDown ^ 2) 0 5 q11EdgeS004G025082P00AtanH1 q11EdgeS004G025082P00AtanH0 q11EdgeS004G025082P00AtanH1_exact hBridge33
theorem q11EdgeS004G025082P00AtanP0_exact : (q11EdgeS004G025082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d425fe1488d8f7ce : q11EdgeS004G025082P00AtanP1 = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanP1_exact : (q11EdgeS004G025082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P00AtanP1 = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d425fe1488d8f7ce
  have hBridge2 : q11EdgeS004G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge10 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1243051139668853089 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00AtanP0 * (q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1243051139668853089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (1243051139668853089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P00AtanP0 * (q11EdgeS004G025082P00AtanDown ^ 2)) = q11EdgeS004G025082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00AtanDown ^ 2) 0 q11EdgeS004G025082P00AtanP0 q11EdgeS004G025082P00AtanP1 q11EdgeS004G025082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c7e2c5f1f8a9857 : q11EdgeS004G025082P00AtanP2 = N3.frac (1545176135832034509657601196664841921) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanP2_exact : (q11EdgeS004G025082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P00AtanP2 = N3.frac (1545176135832034509657601196664841921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0c7e2c5f1f8a9857
  have hBridge2 : q11EdgeS004G025082P00AtanP1 = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d425fe1488d8f7ce
  have hBridge3 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge10 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1243051139668853089 : Int) * (1243051139668853089 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1545176135832034509657601196664841921 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00AtanP1 * (q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (1545176135832034509657601196664841921) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1545176135832034509657601196664841921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1545176135832034509657601196664841921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P00AtanP1 * (q11EdgeS004G025082P00AtanDown ^ 2)) = q11EdgeS004G025082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00AtanDown ^ 2) 1 q11EdgeS004G025082P00AtanP1 q11EdgeS004G025082P00AtanP2 q11EdgeS004G025082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c2caed20a4b702a6 : q11EdgeS004G025082P00AtanP3 = N3.frac (1920732956635125041417527534461081643873374035557543969) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanP3_exact : (q11EdgeS004G025082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P00AtanP3 = N3.frac (1920732956635125041417527534461081643873374035557543969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c2caed20a4b702a6
  have hBridge2 : q11EdgeS004G025082P00AtanP2 = N3.frac (1545176135832034509657601196664841921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0c7e2c5f1f8a9857
  have hBridge3 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge10 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1545176135832034509657601196664841921 : Int) * (1243051139668853089 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1920732956635125041417527534461081643873374035557543969 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00AtanP2 * (q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (1920732956635125041417527534461081643873374035557543969) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1920732956635125041417527534461081643873374035557543969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1920732956635125041417527534461081643873374035557543969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P00AtanP2 * (q11EdgeS004G025082P00AtanDown ^ 2)) = q11EdgeS004G025082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00AtanDown ^ 2) 2 q11EdgeS004G025082P00AtanP2 q11EdgeS004G025082P00AtanP3 q11EdgeS004G025082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c18f121afd4bec4a : q11EdgeS004G025082P00AtanP4 = N3.frac (2387569290744817961330986206129075518755638374458735679243089811918970241) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanP4_exact : (q11EdgeS004G025082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P00AtanP4 = N3.frac (2387569290744817961330986206129075518755638374458735679243089811918970241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c18f121afd4bec4a
  have hBridge2 : q11EdgeS004G025082P00AtanP3 = N3.frac (1920732956635125041417527534461081643873374035557543969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c2caed20a4b702a6
  have hBridge3 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge10 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1920732956635125041417527534461081643873374035557543969 : Int) * (1243051139668853089 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2387569290744817961330986206129075518755638374458735679243089811918970241 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00AtanP3 * (q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (2387569290744817961330986206129075518755638374458735679243089811918970241) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2387569290744817961330986206129075518755638374458735679243089811918970241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2387569290744817961330986206129075518755638374458735679243089811918970241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P00AtanP3 * (q11EdgeS004G025082P00AtanDown ^ 2)) = q11EdgeS004G025082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00AtanDown ^ 2) 3 q11EdgeS004G025082P00AtanP3 q11EdgeS004G025082P00AtanP4 q11EdgeS004G025082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_663d0951a9ef2b1b : q11EdgeS004G025082P00AtanP5 = N3.frac (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanP5_exact : (q11EdgeS004G025082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P00AtanP5 = N3.frac (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_663d0951a9ef2b1b
  have hBridge2 : q11EdgeS004G025082P00AtanP4 = N3.frac (2387569290744817961330986206129075518755638374458735679243089811918970241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c18f121afd4bec4a
  have hBridge3 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge10 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2387569290744817961330986206129075518755638374458735679243089811918970241 : Int) * (1243051139668853089 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00AtanP4 * (q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P00AtanP4 * (q11EdgeS004G025082P00AtanDown ^ 2)) = q11EdgeS004G025082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00AtanDown ^ 2) 4 q11EdgeS004G025082P00AtanP4 q11EdgeS004G025082P00AtanP5 q11EdgeS004G025082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b87a627911a091b6 : q11EdgeS004G025082P00AtanP6 = N3.frac (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanP6_exact : (q11EdgeS004G025082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P00AtanP6 = N3.frac (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b87a627911a091b6
  have hBridge2 : q11EdgeS004G025082P00AtanP5 = N3.frac (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_663d0951a9ef2b1b
  have hBridge3 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1114922033 : Int) * (-1114922033 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1243051139668853089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P00AtanDown ^ 2) = (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanDown) := pow_two q11EdgeS004G025082P00AtanDown
  have hBridge10 : (q11EdgeS004G025082P00AtanDown ^ 2) = N3.frac (1243051139668853089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2967870727898701220496350963700948779992035037477026057506725510681425536388586762391924449 : Int) * (1243051139668853089 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P00AtanP5 * (q11EdgeS004G025082P00AtanDown ^ 2)) = N3.frac (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P00AtanP5 * (q11EdgeS004G025082P00AtanDown ^ 2)) = q11EdgeS004G025082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P00AtanDown ^ 2) 5 q11EdgeS004G025082P00AtanP5 q11EdgeS004G025082P00AtanP6 q11EdgeS004G025082P00AtanP5_exact hBridge19
def q11EdgeS004G025082P00AtanSeries : QI := ⟨((-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377 : Rat) / (45045 * 2 ^ 468)), ((-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS004G025082P00AtanShifted : QI := ⟨((1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103 : Rat) / (4295825958251953125 * 2 ^ 468)), ((292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS004G025082P00AtanPositive : QI := ⟨((735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931 : Rat) / (859165191650390625 * 2 ^ 468)), ((3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G025082P00AtanValue : QI := ⟨((154395009557 : Rat) / 137438953472), ((617580038229 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f356b98cac1509a4 : q11EdgeS004G025082P00AtanSeries.lo = N3.frac (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_027fec89ddbbe40c : q11EdgeS004G025082P00AtanSeries.hi = N3.frac (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanSeries_exact : atser q11EdgeS004G025082P00AtanRatio = q11EdgeS004G025082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P00AtanRatio q11EdgeS004G025082P00AtanDown q11EdgeS004G025082P00AtanUp q11EdgeS004G025082P00AtanH0 q11EdgeS004G025082P00AtanP6 q11EdgeS004G025082P00AtanSeries
    q11EdgeS004G025082P00AtanDown_exact q11EdgeS004G025082P00AtanUp_exact q11EdgeS004G025082P00AtanH0_exact q11EdgeS004G025082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P00AtanDown = N3.frac (-1114922033) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G025082P00AtanUp = N3.frac (-17838752527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P00AtanH0 = N3.frac (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_bb7b136eb4b3e7ec
  have hBridge7 : q11EdgeS004G025082P00AtanP6 = N3.frac (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b87a627911a091b6
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1114922033 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114922032 rfl
  have hBridge11 : q11EdgeS004G025082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1114922033 : Int) * (8136986143120026952434654140099771899130732574583578685938268499419115685838230218713551344548750288145389998373 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-9072105133180209412823238893531904508615107294834047676941762827872219779516948944570147309714176138868394016563891852309 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanH0) = N3.frac (-9072105133180209412823238893531904508615107294834047676941762827872219779516948944570147309714176138868394016563891852309) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082P00AtanDown) = N3.frac (1114922033) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1114922033) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1114922033 : Int) * (3689215090704309132866404001189266491649266027992178957329154291309767675245892686528592211101745107368272961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4113187189102327740275878266405271414648377202886875071205240952637760409242834448964289740629522824954838169377049713 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082P00AtanDown) * q11EdgeS004G025082P00AtanP6) = N3.frac (4113187189102327740275878266405271414648377202886875071205240952637760409242834448964289740629522824954838169377049713) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4113187189102327740275878266405271414648377202886875071205240952637760409242834448964289740629522824954838169377049713 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (4113187189102327740275878266405271414648377202886875071205240952637760409242834448964289740629522824954838169377049713 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082P00AtanDown) * q11EdgeS004G025082P00AtanP6) / (13 : Rat)) = N3.frac (4113187189102327740275878266405271414648377202886875071205240952637760409242834448964289740629522824954838169377049713) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-9072105133180209412823238893531904508615107294834047676941762827872219779516948944570147309714176138868394016563891852309 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (4113187189102327740275878266405271414648377202886875071205240952637760409242834448964289740629522824954838169377049713 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanH0) - (((-q11EdgeS004G025082P00AtanDown) * q11EdgeS004G025082P00AtanP6) / (13 : Rat))) = N3.frac (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-9072105133180209412823238893531904508615107294834047676941762827872219779516948944570147309714176138868394016563891852309 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (4113187189102327740275878266405271414648377202886875071205240952637760409242834448964289740629522824954838169377049713 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-556943467729998437452953547059414633785917914096910747393873939244695708012840297704581160242949209166547590469495755656046873691940125011057287 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanH0) + (((-q11EdgeS004G025082P00AtanDown) * q11EdgeS004G025082P00AtanP6) / (13 : Rat))) = N3.frac (-556943467729998437452953547059414633785917914096910747393873939244695708012840297704581160242949209166547590469495755656046873691940125011057287) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17838752527 : Int) * 68719476736 - (-1114922033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G025082P00AtanUp - q11EdgeS004G025082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-556943467729998437452953547059414633785917914096910747393873939244695708012840297704581160242949209166547590469495755656046873691940125011057287 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanH0) + (((-q11EdgeS004G025082P00AtanDown) * q11EdgeS004G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P00AtanUp - q11EdgeS004G025082P00AtanDown)) = N3.frac (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082P00AtanSeries.lo = N3.frac (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f356b98cac1509a4
  have hBridge53 : q11EdgeS004G025082P00AtanSeries.hi = N3.frac (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_027fec89ddbbe40c
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanH0) - (((-q11EdgeS004G025082P00AtanDown) * q11EdgeS004G025082P00AtanP6) / (13 : Rat))) = q11EdgeS004G025082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082P00AtanDown * q11EdgeS004G025082P00AtanH0) + (((-q11EdgeS004G025082P00AtanDown) * q11EdgeS004G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P00AtanUp - q11EdgeS004G025082P00AtanDown)) = q11EdgeS004G025082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3c70728aa3054876 : q11EdgeS004G025082P00AtanShifted.lo = N3.frac (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1eabacad7751f022 : q11EdgeS004G025082P00AtanShifted.hi = N3.frac (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanShifted_exact : atanS q11EdgeS004G025082P00AtanReduced = q11EdgeS004G025082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P00AtanReduced q11EdgeS004G025082P00AtanRatio q11EdgeS004G025082P00AtanIndex q11EdgeS004G025082P00AtanSeries q11EdgeS004G025082P00AtanShifted
    q11EdgeS004G025082P00AtanIndex_exact q11EdgeS004G025082P00AtanRatio_exact q11EdgeS004G025082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P00AtanSeries.lo = N3.frac (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f356b98cac1509a4
  have hBridge9 : q11EdgeS004G025082P00AtanSeries.hi = N3.frac (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_027fec89ddbbe40c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-556943467729998437452982051446635112917158025933296935924777452498711714057083750024382939922585262009278912997398318249223810720453907965568377 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G025082P00AtanSeries.lo) = N3.frac (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-556943467698774710860035520721987217054736612741587170378798024837557144835643893502055058695490297385807348645646508881607767718681089776261767 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G025082P00AtanSeries.hi) = N3.frac (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P00AtanShifted.lo = N3.frac (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c70728aa3054876
  have hBridge21 : q11EdgeS004G025082P00AtanShifted.hi = N3.frac (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1eabacad7751f022
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G025082P00AtanSeries.lo) = q11EdgeS004G025082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G025082P00AtanSeries.hi) = q11EdgeS004G025082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ba93cb601c0fb58a : q11EdgeS004G025082P00AtanPositive.lo = N3.frac (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42dcb91a7341a671 : q11EdgeS004G025082P00AtanPositive.hi = N3.frac (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P00AtanPositive_exact : atanP q11EdgeS004G025082P00AtanMagnitude = q11EdgeS004G025082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P00AtanMagnitude q11EdgeS004G025082P00AtanReduced q11EdgeS004G025082P00AtanShifted q11EdgeS004G025082P00AtanPositive
    q11EdgeS004G025082P00AtanReduced_exact q11EdgeS004G025082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P00AtanMagnitude = N3.frac (10401709017503919285159) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (10401709017503919285159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5410106947953919285158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P00AtanShifted.lo = N3.frac (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c70728aa3054876
  have hBridge24 : q11EdgeS004G025082P00AtanShifted.hi = N3.frac (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1eabacad7751f022
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) - (292977776700261696270653184425600483332250626222303099386730506449749542368765126646032647687326719639489056136824003034287292716288587007054256092037737461461 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P00AtanShifted.hi) = N3.frac (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1464888883498330754738573483890234245969341484116537391844985115791743967035300125482926136506409323971538375990490645868535729311273879372414719127609135558103 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P00AtanShifted.lo) = N3.frac (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P00AtanPositive.lo = N3.frac (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba93cb601c0fb58a
  have hBridge46 : q11EdgeS004G025082P00AtanPositive.hi = N3.frac (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_42dcb91a7341a671
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P00AtanShifted.hi) = q11EdgeS004G025082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P00AtanShifted.lo) = q11EdgeS004G025082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P00AtanValue_exact : atanI q11EdgeS004G025082P00AtanArgument = q11EdgeS004G025082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P00AtanArgument q11EdgeS004G025082P00AtanMagnitude q11EdgeS004G025082P00AtanPositive q11EdgeS004G025082P00AtanValue
    q11EdgeS004G025082P00AtanMagnitude_exact q11EdgeS004G025082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P00AtanArgument = N3.frac (10401709017503919285159) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (10401709017503919285159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10401709017503919285159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P00AtanPositive.lo = N3.frac (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba93cb601c0fb58a
  have hBridge10 : q11EdgeS004G025082P00AtanPositive.hi = N3.frac (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_42dcb91a7341a671
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1235160076456 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219358458358429868345333288211944987345841291580671220773200126796078455624475047089989917864062917488873460038975937301486748902744608015730630434981419155456 rfl
  have hInt13 : (735593805804449646481869028608289445432876363104232969833001702625879623523617612703380872934669094945600037947305480769902614207786499147507820230783300421931 : Int) * 1099511627776 < ((1235160076456 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 435450548359482379350552530314358297653354210262533619734394393645759479036885142034575599723966678724817495676109262398834573704474335574669369565018580844543 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P00AtanPositive.lo) = N3.frac (1235160076456) 1099511627776 := root129_rdn_cert (1235160076456 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1235160076458 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1096792313394241749123998995224557740006950731241069007712690264698485901926722356566297150120125852705394408726570150327594332075454855165789020840021869985791 rfl
  have hInt17 : (3677969029025225959040407806447163204048690607979300536378655817132481983439303434275187414970103753682021232369857513057756079201978681392903695551676527448617 : Int) * 1099511627776 ≤ (1235160076458 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2177252720195319489355430097406958684989026777974955194825282337510703771380078589056530437820022128363060369848855848174012280960639862786210979159978130014208 rfl
  have hBridge18 : (rup q11EdgeS004G025082P00AtanPositive.hi) = N3.frac (1235160076458) 1099511627776 := root129_rup_cert (1235160076458 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P00AtanValue.lo = N3.frac (154395009557) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G025082P00AtanValue.hi = N3.frac (617580038229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1235160076456 : Int) * 137438953472 = (154395009557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P00AtanPositive.lo) = q11EdgeS004G025082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1235160076458 : Int) * 549755813888 = (617580038229 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P00AtanPositive.hi) = q11EdgeS004G025082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P00 : EV := ⟨⟨((193405614293 : Rat) / 549755813888), ((386811228591 : Rat) / 1099511627776)⟩, ⟨((1456106265053 : Rat) / 2199023255552), ((1456106265055 : Rat) / 2199023255552)⟩, ⟨((154395009557 : Rat) / 137438953472), ((617580038229 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G025082P00AtU_exact : edge q11EdgeS004G025082P00U q11EdgeS004G025082Y = q11EdgeS004G025082P00 := by
  refine q11Edge082_exact q11EdgeS004G025082P00U q11EdgeS004G025082Y q11EdgeS004G025082P00LogArgument q11EdgeS004G025082P00AtanArgument q11EdgeS004G025082P00LogValue q11EdgeS004G025082P00AtanValue q11EdgeS004G025082P00
    q11EdgeS004G025082P00LogArgument_exact q11EdgeS004G025082P00AtanArgument_exact q11EdgeS004G025082P00LogValue_exact q11EdgeS004G025082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P00U = N3.frac (10401709017503919285159) (5950252330075164205000) := rfl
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
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (10401709017503919285159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10401709017503919285159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P00LogValue.lo = N3.frac (1456106265053) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G025082P00LogValue.hi = N3.frac (1456106265055) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1456106265053 : Int) * (2199023255552 : Int) = (1456106265053 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.lo) = N3.frac (1456106265053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1456106265055 : Int) * (2199023255552 : Int) = (1456106265055 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.hi) = N3.frac (1456106265055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P00AtanValue.lo = N3.frac (154395009557) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G025082P00AtanValue.hi = N3.frac (617580038229) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1456106265053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-742916990499 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.lo) - (1 : Rat)) = N3.frac (-742916990499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10401709017503919285159 : Int) * (-742916990499 : Int) * (13084743250237761270940077916160000 : Int) = (-7727606359330321828267731674704341 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.lo) - (1 : Rat))) = N3.frac (-7727606359330321828267731674704341) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1277806958031031374115241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (154395009557 : Int) * (1277806958031031374115241984 : Int) = (1204185076926426919827109375 : Int) * 1190050466015032841 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.lo) = N3.frac (1204185076926426919827109375) (1277806958031031374115241984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1277806958031031374115241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7727606359330321828267731674704341 : Int) * 1277806958031031374115241984 + (1204185076926426919827109375 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (4603248828396289830761868325295659 : Int) * 13084743250237761270940077916160000 * 1277806958031031374115241984 := rfl
  have hBridge57 : ((q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.lo)) = N3.frac (4603248828396289830761868325295659) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1456106265055 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-742916990497 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.hi) - (1 : Rat)) = N3.frac (-742916990497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10401709017503919285159 : Int) * (-742916990497 : Int) * (13084743250237761270940077916160000 : Int) = (-7727606359309518410232723836134023 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.hi) - (1 : Rat))) = N3.frac (-7727606359309518410232723836134023) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (617580038229 : Int) * (5111227832124125496460967936 : Int) = (4816740307713507057542109375 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.hi) = N3.frac (4816740307713507057542109375) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7727606359309518410232723836134023 : Int) * 5111227832124125496460967936 + (4816740307713507057542109375 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (4603248828437059657075076163865977 : Int) * 13084743250237761270940077916160000 * 5111227832124125496460967936 := rfl
  have hBridge77 : ((q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.hi)) = N3.frac (4603248828437059657075076163865977) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (386811228586 : Int) * 13084743250237761270940077916160000 ≤ (4603248828396289830761868325295659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11130249597557042640388800206864384 rfl
  have hInt80 : (4603248828396289830761868325295659 : Int) * 1099511627776 < ((386811228586 : Int)+1) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1954493652680718630551277709295615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.lo))) = N3.frac (386811228586) 1099511627776 := root129_rdn_cert (386811228586 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((386811228591 : Int)-1) * 13084743250237761270940077916160000 < (4603248828437059657075076163865977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3618174690385944951281469360177151 rfl
  have hInt84 : (4603248828437059657075076163865977 : Int) * 1099511627776 ≤ (386811228591 : Int) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9466568559851816319658608555982848 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.hi))) = N3.frac (386811228591) 1099511627776 := root129_rup_cert (386811228591 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P00.g.lo = N3.frac (193405614293) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (386811228586 : Int) * 549755813888 = (193405614293 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.lo))) = q11EdgeS004G025082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P00.g.hi = N3.frac (386811228591) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (386811228591 : Int) * 1099511627776 = (386811228591 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P00AtanValue.hi))) = q11EdgeS004G025082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P00.l.lo = N3.frac (1456106265053) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1456106265053 : Int) * 2199023255552 = (1456106265053 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.lo) = q11EdgeS004G025082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P00.l.hi = N3.frac (1456106265055) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1456106265055 : Int) * 2199023255552 = (1456106265055 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P00LogValue.hi) = q11EdgeS004G025082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P00.a.lo = N3.frac (154395009557) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (154395009557 : Int) * 137438953472 = (154395009557 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G025082P00AtanValue.lo = q11EdgeS004G025082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P00.a.hi = N3.frac (617580038229) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (617580038229 : Int) * 549755813888 = (617580038229 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G025082P00AtanValue.hi = q11EdgeS004G025082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P00_exact : edge (q11EdgeS004G025082X - pinnedEdge 0) q11EdgeS004G025082Y = q11EdgeS004G025082P00 := by
  rw [q11EdgeS004G025082P00U_exact]
  exact q11EdgeS004G025082P00AtU_exact

end Li2Lean.P0.Q11Data
end
